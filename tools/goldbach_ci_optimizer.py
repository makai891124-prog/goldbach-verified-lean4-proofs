#!/usr/bin/env python3
"""Goldbach CI v4 Remote Parallel Compile & Parallel Replay Optimizer (`goldbach_ci_optimizer.py`).

Zero-dependency Python 3.10+ toolkit engineered to diagnose and eliminate remote
`compile_timeout` (7,200s bare `lean`) and `replay_timeout` (7,200s `leck`) failures
on Goldbach CI v4 (`tier=standard` 4C/32GiB and `tier=grh` 8C/64GiB).

Subcommands:
  1. `audit-bundle <dir>`        : Full module import DAG, critical-path depth, Hasse transitive
                                   redundancy, Compute/Proof coupling check, intra-module level-0
                                   `leck -t` readiness, `lean_guard` v2.10.0 compliance, and
                                   `--compile-profile` recommendation.
  2. `audit-receipts <json>`     : Forensic timeout analysis across Goldbach CI submission logs.
  3. `optimize-waves <workload>` : Exact Global Minimax `lcm(8,4)=8`-aligned wave balancer for
                                   combinatorial `decide +kernel` certificates (`<= 128` files).
  4. `compare-bundles`           : Side-by-side before/after DAG & makespan comparison table.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import sys
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

IMPORT_RE = re.compile(r"^import\s+([A-Za-z][A-Za-z0-9_.]*)\s*$", re.MULTILINE)
DECL_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(?:theorem|def|lemma|abbrev|structure|inductive|instance|noncomputable\s+def)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
SET_OPT_RE = re.compile(
    r"set_option\s+(maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats)\s+([0-9]+)\s+in\b"
)
FORBIDDEN_RE = re.compile(r"\b(?:sorry|admit|native_decide|bv_decide|unsafe|partial)\b")
TACTIC_BOMB_RE = re.compile(
    r"\b(?:interval_cases|fin_cases)\b[^\n;]*(?:\n[^\n;]*){0,3}?<;>\s*try\s*\(?\s*decide(?!\s*\+\s*kernel)\b"
)

MAX_FILES = 128
MAX_FILE_BYTES = 128 * 1024
MAX_TOTAL_BYTES = 16 * 1024 * 1024
MAX_HB_PER_FILE = 1000


def strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif i + 1 < n and text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and i + 1 < n and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def module_name_from_path(root: Path, path: Path, lean_root: Path | None = None) -> str:
    if lean_root is not None:
        rel = path.resolve().relative_to(lean_root.resolve()).with_suffix("")
        return ".".join(rel.parts)
    # Auto-detect standard `.../Conjectures/...` or `.../lean/...` layouts when auditing subdirectories
    abs_parts = list(path.resolve().with_suffix("").parts)
    for marker in ("Conjectures", "ResearchSupport"):
        if marker in abs_parts:
            idx = len(abs_parts) - 1 - abs_parts[::-1].index(marker)
            return ".".join(abs_parts[idx:])
    rel = path.relative_to(root).with_suffix("")
    parts = list(rel.parts)
    if parts and parts[0] == "lean":
        parts = parts[1:]
    return ".".join(parts)


def compute_hasse_redundant_edges(nodes: list[str], deps: dict[str, set[str]]) -> tuple[int, dict[str, list[str]]]:
    """Count and list transitive-redundant import edges (u -> v where u reaches v via >= 2 hops)."""
    reach: dict[str, set[str]] = {}

    def get_reach(u: str) -> set[str]:
        if u in reach:
            return reach[u]
        r: set[str] = set()
        for w in deps.get(u, ()):
            r.add(w)
            r |= get_reach(w)
        reach[u] = r
        return r

    for u in nodes:
        get_reach(u)

    redundant: dict[str, list[str]] = {}
    tot_red = 0
    for u in nodes:
        du = deps.get(u, set())
        red_u = []
        for v in sorted(du):
            if any(v in reach[w] for w in du if w != v):
                red_u.append(v)
        if red_u:
            redundant[u] = red_u
            tot_red += len(red_u)
    return tot_red, redundant


def analyze_intra_module_dag(text: str) -> dict[str, Any]:
    """Estimate intra-module declaration DAG flatness for `leck -t` multi-thread replay."""
    clean = strip_lean_comments(text)
    matches = list(DECL_RE.finditer(clean))
    if not matches:
        return {"decl_count": 0, "decide_kernel_count": 0, "level0_ratio": 1.0, "max_chain_depth": 0}

    names: list[str] = []
    bodies: list[str] = []
    for idx, m in enumerate(matches):
        names.append(m.group(1))
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        bodies.append(clean[start:end])

    name_to_idx = {nm: i for i, nm in enumerate(names)}
    # Fast identifier scan using word tokens
    levels = [0] * len(names)
    indeg0 = 0
    for i, body in enumerate(bodies):
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", body))
        dep_lvls = [levels[name_to_idx[t]] for t in tokens if t in name_to_idx and name_to_idx[t] < i]
        if not dep_lvls:
            levels[i] = 0
            indeg0 += 1
        else:
            levels[i] = 1 + max(dep_lvls)

    dec_k = clean.count("decide +kernel")
    return {
        "decl_count": len(names),
        "decide_kernel_count": dec_k,
        "level0_count": indeg0,
        "level0_ratio": round(indeg0 / max(1, len(names)), 4),
        "max_chain_depth": (max(levels) + 1) if levels else 0,
    }


def simulate_list_schedule(
    nodes: list[str],
    deps: dict[str, set[str]],
    weights: dict[str, float],
    workers: int,
) -> float:
    """Critical-path-first list scheduling makespan simulator on a DAG with `workers` parallel slots."""
    rdeps: dict[str, list[str]] = defaultdict(list)
    indeg: dict[str, int] = {}
    for u in nodes:
        du = deps.get(u, set())
        indeg[u] = len(du)
        for v in du:
            rdeps[v].append(u)

    # Compute upward critical-path priority (bottom-level)
    blvl: dict[str, float] = {}

    def get_blvl(u: str) -> float:
        if u in blvl:
            return blvl[u]
        mx = max((get_blvl(c) for c in rdeps[u]), default=0.0)
        blvl[u] = weights[u] + mx
        return blvl[u]

    for u in nodes:
        get_blvl(u)

    ready = [u for u in nodes if indeg[u] == 0]
    running: list[tuple[float, str]] = []  # (finish_time, node)
    now = 0.0
    done = 0

    while done < len(nodes):
        ready.sort(key=lambda u: (-blvl[u], -weights[u], u))
        while ready and len(running) < workers:
            u = ready.pop(0)
            running.append((now + weights[u], u))
        running.sort(key=lambda x: x[0])
        fin_t, u = running.pop(0)
        now = fin_t
        done += 1
        for c in rdeps[u]:
            indeg[c] -= 1
            if indeg[c] == 0:
                ready.append(c)
    return now


def audit_bundle(bundle_dir: Path, sample_intra: int = 8, lean_root: Path | None = None) -> dict[str, Any]:
    lean_files = sorted(bundle_dir.rglob("*.lean"))
    if not lean_files:
        raise SystemExit(f"No .lean files found under {bundle_dir}")

    mod_to_path: dict[str, Path] = {}
    for f in lean_files:
        mod_to_path[module_name_from_path(bundle_dir, f, lean_root=lean_root)] = f
    nodes = sorted(mod_to_path.keys())
    node_set = set(nodes)

    deps: dict[str, set[str]] = {}
    sizes: dict[str, int] = {}
    decide_counts: dict[str, int] = {}
    hb_counts: dict[str, int] = {}
    guard_issues: list[str] = []

    for mod in nodes:
        f = mod_to_path[mod]
        raw = f.read_bytes()
        sz = len(raw)
        sizes[mod] = sz
        txt = raw.decode("utf-8", errors="replace")
        if sz > MAX_FILE_BYTES:
            guard_issues.append(f"{mod}: {sz} B > 128 KiB limit")
        clean = strip_lean_comments(txt)
        imps = [m.group(1) for m in IMPORT_RE.finditer(clean)]
        deps[mod] = {imp for imp in imps if imp in node_set}
        decide_counts[mod] = clean.count("decide +kernel")

        # Count maxHeartbeats directives & check single-line rule
        hb_cnt = 0
        for ln_no, ln in enumerate(txt.splitlines(), 1):
            opts = list(SET_OPT_RE.finditer(ln))
            if len(opts) > 1:
                guard_issues.append(f"{mod}:{ln_no}: multiple set_option on one line")
            for om in opts:
                if om.group(1) == "maxHeartbeats":
                    hb_cnt += 1
        bomb_m = TACTIC_BOMB_RE.search(clean)
        if bomb_m:
            ln_no = clean[: bomb_m.start()].count("\n") + 1
            guard_issues.append(f"{mod}:{ln_no}: disallowed proof-bomb 'interval_cases/fin_cases <;> try decide'")
        hb_counts[mod] = hb_cnt
        if hb_cnt > MAX_HB_PER_FILE:
            guard_issues.append(f"{mod}: {hb_cnt} maxHeartbeats > {MAX_HB_PER_FILE}")
        if FORBIDDEN_RE.search(txt):
            guard_issues.append(f"{mod}: contains forbidden token")

    tot_bytes = sum(sizes.values())
    if len(nodes) > MAX_FILES:
        guard_issues.append(f"file_count={len(nodes)} > {MAX_FILES}")
    if tot_bytes > MAX_TOTAL_BYTES:
        guard_issues.append(f"total_bytes={tot_bytes} > 16 MiB")

    # Topological wave depths
    indeg = {u: len(deps[u]) for u in nodes}
    rdeps: dict[str, list[str]] = defaultdict(list)
    for u in nodes:
        for v in deps[u]:
            rdeps[v].append(u)

    q = deque([u for u in nodes if indeg[u] == 0])
    wave: dict[str, int] = {u: 0 for u in q}
    topo: list[str] = []
    while q:
        u = q.popleft()
        topo.append(u)
        for c in rdeps[u]:
            wave[c] = max(wave.get(c, 0), wave[u] + 1)
            indeg[c] -= 1
            if indeg[c] == 0:
                q.append(c)

    if len(topo) != len(nodes):
        raise SystemExit(f"Import cycle detected in {bundle_dir}!")

    wave_hist: dict[int, int] = defaultdict(int)
    for u in nodes:
        wave_hist[wave[u]] += 1
    max_wave = max(wave.values(), default=0)

    # Hasse transitive redundancy
    tot_edges = sum(len(deps[u]) for u in nodes)
    red_edges, _ = compute_hasse_redundant_edges(nodes, deps)

    # Check Compute/Proof coupling on heavy decide +kernel modules
    heavy_check_mods = [u for u in nodes if decide_counts[u] >= 20]
    coupled_proof_imports = 0
    proof_keywords = (".Support", ".Carrier", ".Lift", ".Transport", ".Close")
    for u in heavy_check_mods:
        # Check transitive closure of u
        seen: set[str] = set()
        stk = list(deps[u])
        while stk:
            cur = stk.pop()
            if cur in seen:
                continue
            seen.add(cur)
            stk.extend(deps[cur])
        if any(any(p.endswith(kw) for kw in proof_keywords) for p in seen):
            coupled_proof_imports += 1

    # Sample intra-module declaration DAG on heaviest decide+kernel modules (or largest modules)
    sample_targets = (
        sorted(heavy_check_mods, key=lambda u: -decide_counts[u])[:sample_intra]
        if heavy_check_mods
        else sorted(nodes, key=lambda u: -sizes[u])[:sample_intra]
    )
    intra_stats = [
        analyze_intra_module_dag(mod_to_path[u].read_text(encoding="utf-8", errors="replace"))
        for u in sample_targets
    ]
    avg_level0 = (
        round(sum(x["level0_ratio"] for x in intra_stats) / len(intra_stats), 4)
        if intra_stats
        else 1.0
    )
    max_intra_chain = max((x["max_chain_depth"] for x in intra_stats), default=0)

    # Compute unit-weight & size/decide-weighted parallel efficiency at 8j and 4j
    if heavy_check_mods:
        weights = {u: float(max(1, decide_counts[u])) for u in nodes}
    else:
        weights = {u: float(max(1000, sizes[u])) for u in nodes}
    tot_w = sum(weights.values())
    ms_1 = tot_w
    ms_4 = simulate_list_schedule(nodes, deps, weights, 4)
    ms_8 = simulate_list_schedule(nodes, deps, weights, 8)

    # Wave alignment score for heavy checks wrt lcm(8,4)=8
    n_heavy = len(heavy_check_mods)
    aligned_8 = (n_heavy % 8 == 0) if n_heavy > 0 else None
    aligned_4 = (n_heavy % 4 == 0) if n_heavy > 0 else None

    # Profile recommendation
    is_swar = bool(heavy_check_mods)
    rec_profile = "auto (8j1t on GRH 8C/64GiB)" if (ms_8 < ms_4 * 0.85) else "4j1t"
    if not is_swar and tot_bytes > 8 * 1024 * 1024 and max_wave > 40:
        rec_profile = "REPACK_WAVEFRONT_FIRST (serial chain detected!)"

    return {
        "bundle_dir": str(bundle_dir),
        "file_count": len(nodes),
        "total_bytes": tot_bytes,
        "total_mib": round(tot_bytes / (1024 * 1024), 2),
        "max_file_bytes": max(sizes.values()),
        "max_hb_per_file": max(hb_counts.values()),
        "dag_critical_path_waves": max_wave + 1,
        "wave_width_max": max(wave_hist.values(), default=0),
        "wave_histogram": dict(sorted(wave_hist.items())),
        "total_internal_edges": tot_edges,
        "hasse_redundant_edges": red_edges,
        "heavy_kernel_modules": n_heavy,
        "heavy_coupled_to_proof_stack": coupled_proof_imports,
        "heavy_aligned_lcm8": aligned_8,
        "heavy_aligned_4": aligned_4,
        "intra_module_avg_level0_ratio": avg_level0,
        "intra_module_max_chain_depth": max_intra_chain,
        "parallel_speedup_4j": round(ms_1 / max(1e-9, ms_4), 3),
        "parallel_speedup_8j": round(ms_1 / max(1e-9, ms_8), 3),
        "parallel_eff_4j_pct": round(100.0 * (ms_1 / max(1e-9, ms_4)) / 4.0, 1),
        "parallel_eff_8j_pct": round(100.0 * (ms_1 / max(1e-9, ms_8)) / 8.0, 1),
        "recommended_compile_profile": rec_profile,
        "lean_guard_violations": len(guard_issues),
        "lean_guard_sample": guard_issues[:10],
    }


def optimize_waves_from_workload(workload_path: Path, n_check_files: int = 112, n_bands: int = 3) -> dict[str, Any]:
    """Compute exact global minimax lcm(8,4)-aligned wave schedule vs naive byte-partitioned 8-band schedule."""
    w = json.loads(workload_path.read_text(encoding="utf-8"))
    profiles = w["profiles"]
    n_groups = len(profiles)
    group_costs = [sum(1 + sum(tc) for tc in g) for g in profiles]
    tot_cost = sum(group_costs)
    n_rows = sum(len(g) for g in profiles)
    n_triples = sum(len(tc) for g in profiles for tc in g)

    # Naive equal-group 8-band split across 104 files (old v2 behavior)
    old_bands = 8
    old_per_band = 13  # 8 * 13 = 104
    old_band_avgs = []
    for b in range(old_bands):
        g0 = (b * n_groups) // old_bands
        g1 = ((b + 1) * n_groups) // old_bands
        bc = sum(group_costs[g0:g1])
        old_band_avgs.append(bc / old_per_band)
    old_max_bucket = max(old_band_avgs)
    old_avg_bucket = tot_cost / (old_bands * old_per_band)
    # 104 files = 26 waves of 4 (4j1t) and 13 waves of 8 (8j1t)
    # Approximate makespan: sum of waves weighted by heaviest bands
    old_sorted_buckets = sorted([avg for avg in old_band_avgs for _ in range(old_per_band)], reverse=True)
    old_makespan_4j = sum(old_sorted_buckets[i] for i in range(0, len(old_sorted_buckets), 4))
    old_makespan_8j = sum(old_sorted_buckets[i] for i in range(0, len(old_sorted_buckets), 8))

    # Optimal minimax DP over n_bands contiguous group bands covering n_check_files (multiple of 8!)
    assert n_check_files % 8 == 0, "n_check_files must be a multiple of lcm(8,4)=8!"
    base_f = n_check_files // n_bands
    rem_f = n_check_files % n_bands
    band_file_counts = [base_f + (1 if b < rem_f else 0) for b in range(n_bands)]

    pref = [0]
    for c in group_costs:
        pref.append(pref[-1] + c)

    # Exact 3-band minimax search (O(G^2))
    best_max = float("inf")
    best_bounds = [0, n_groups // 3, (2 * n_groups) // 3, n_groups]
    if n_bands == 3:
        for b1 in range(1, n_groups - 1):
            a0 = pref[b1] / band_file_counts[0]
            if a0 >= best_max:
                continue
            for b2 in range(b1 + 1, n_groups):
                a1 = (pref[b2] - pref[b1]) / band_file_counts[1]
                a2 = (pref[n_groups] - pref[b2]) / band_file_counts[2]
                m = max(a0, a1, a2)
                if m < best_max:
                    best_max = m
                    best_bounds = [0, b1, b2, n_groups]
    else:
        raise ValueError("Currently supports n_bands=3")

    # Simulate exact LPT bucket packing inside each optimal band
    all_opt_buckets: list[int] = []
    for b in range(n_bands):
        g0, g1 = best_bounds[b], best_bounds[b + 1]
        units = sorted(
            [1 + sum(tc) for gi in range(g0, g1) for tc in profiles[gi]],
            reverse=True,
        )
        bkts = [0] * band_file_counts[b]
        for u in units:
            bi = min(range(len(bkts)), key=lambda idx: bkts[idx])
            bkts[bi] += u
        all_opt_buckets.extend(bkts)

    all_opt_buckets.sort(reverse=True)
    opt_makespan_4j = sum(all_opt_buckets[i] for i in range(0, len(all_opt_buckets), 4))
    opt_makespan_8j = sum(all_opt_buckets[i] for i in range(0, len(all_opt_buckets), 8))

    return {
        "workload": str(workload_path.parent.name),
        "groups": n_groups,
        "rows": n_rows,
        "triples": n_triples,
        "total_cost": tot_cost,
        "old_104_8band": {
            "files": 104,
            "avg_bucket": round(old_avg_bucket),
            "max_bucket": round(old_max_bucket),
            "skew_pct": round(100.0 * (old_max_bucket / old_avg_bucket - 1.0), 2),
            "makespan_4j_cost": round(old_makespan_4j),
            "makespan_8j_cost": round(old_makespan_8j),
        },
        "opt_minimax": {
            "files": n_check_files,
            "bands": n_bands,
            "band_bounds": best_bounds,
            "min_bucket": min(all_opt_buckets),
            "avg_bucket": round(sum(all_opt_buckets) / len(all_opt_buckets)),
            "max_bucket": max(all_opt_buckets),
            "skew_pct": round(100.0 * (max(all_opt_buckets) / (sum(all_opt_buckets) / len(all_opt_buckets)) - 1.0), 2),
            "makespan_4j_cost": opt_makespan_4j,
            "makespan_8j_cost": opt_makespan_8j,
        },
        "max_bucket_reduction_pct": round(100.0 * (1.0 - max(all_opt_buckets) / old_max_bucket), 2),
        "makespan_4j_gain_pct": round(100.0 * (1.0 - opt_makespan_4j / old_makespan_4j), 2),
        "makespan_8j_gain_pct": round(100.0 * (1.0 - opt_makespan_8j / old_makespan_8j), 2),
    }


def audit_receipts(status_json: Path) -> dict[str, Any]:
    data = json.loads(status_json.read_text(encoding="utf-8"))
    subs = data.get("submissions", [])
    buckets: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for s in subs:
        diag = str(s.get("diagnostic") or "")
        st = str(s.get("state") or "")
        ver = str(s.get("verdict") or "")
        tail = " | ".join(s.get("ci_log_tail") or [])
        if st == "accepted":
            cat = "ACCEPTED"
        elif "compile_timeout" in diag:
            cat = "COMPILE_TIMEOUT_4J1T"
        elif "maximum number of heartbeats (200000)" in diag:
            cat = "BARE_LEAN_WHNF_HEARTBEAT_TIMEOUT"
        elif "disallowed set_option" in diag:
            cat = "STATIC_GUARD_SETOPTION_SYNTAX"
        elif "unknownIdentifier" in diag:
            cat = "MISSING_DAG_EDGE"
        elif ver == "superseded" and "[LECK" in tail:
            cat = "REPLAY_4J1T_ASYMMETRY_SUPERSEDED"
        elif ver == "superseded":
            cat = "COMPILE_4J1T_SLOW_SUPERSEDED"
        else:
            cat = f"OTHER_{st}_{ver}"
        buckets[cat].append({
            "gap": s.get("gap"),
            "problem": s.get("problem"),
            "submission_id": (s.get("submission_id") or "")[:10],
            "points": s.get("points"),
            "ci_stage": s.get("ci_stage"),
            "published_sha": (s.get("published_sha") or "")[:10] or None,
            "tail_last": (s.get("ci_log_tail") or [""])[-1][:140],
        })
    return {
        "total_submissions": len(subs),
        "category_counts": {k: len(v) for k, v in buckets.items()},
        "categories": dict(buckets),
    }


def wavefront_pack_dag(
    units: list[str],
    deps: dict[str, set[str]],
    sizes: dict[str, int],
    *,
    max_chunk_bytes: int = 98_000,
    max_chunks: int = 120,
    micro_roots: set[str] | None = None,
) -> dict[str, Any]:
    """Wavefront Subtree-Growing DAG packer + Hasse transitive import reduction.

    Compresses long DFS serial chains (depth ~100+) into ~16-18 parallel wavefronts
    matching Goldbach CI v4's `8j/1t` GRH compile pool and `4j/1t` `leck` replay pool.
    """
    unit_set = set(units)
    micro_roots = set(micro_roots or ()) & unit_set
    chunks: list[list[str]] = []
    unit_to_chunk: dict[str, int] = {}

    # Wave 0: isolate micro-roots so downstream chunks import a tiny (~2.5 KiB) .olean
    if micro_roots:
        chunks.append(sorted(micro_roots))
        for u in micro_roots:
            unit_to_chunk[u] = 0

    assigned: set[str] = set(micro_roots)
    remaining = unit_set - assigned
    rdeps: dict[str, set[str]] = defaultdict(set)
    for u in units:
        for v in deps.get(u, ()):
            if v in unit_set:
                rdeps[v].add(u)

    # Bottom-level priority for critical-path-first cone growing
    blvl: dict[str, int] = {}

    def get_blvl(u: str) -> int:
        if u in blvl:
            return blvl[u]
        blvl[u] = 1 + max((get_blvl(c) for c in rdeps[u]), default=0)
        return blvl[u]

    for u in units:
        get_blvl(u)

    while remaining:
        ready = sorted(
            [u for u in remaining if deps.get(u, set()).issubset(assigned)],
            key=lambda u: (-blvl[u], -sizes.get(u, 0), u),
        )
        if not ready:
            raise ValueError("Cycle detected in unit dependency graph!")

        # Grow self-contained dependency cones from the current wavefront
        wave_pool = set(ready)
        while wave_pool:
            seed = max(wave_pool, key=lambda u: (blvl[u], sizes.get(u, 0), u))
            wave_pool.remove(seed)
            chunk = [seed]
            c_bytes = sizes.get(seed, 0)
            c_set = {seed}

            # Greedily absorb children whose ALL external dependencies are already in assigned ∪ c_set
            frontier = set(rdeps[seed]) & remaining
            while frontier:
                elig = [
                    x for x in frontier
                    if x not in c_set
                    and (deps.get(x, set()) - assigned - c_set) == set()
                    and c_bytes + sizes.get(x, 0) <= max_chunk_bytes
                ]
                if not elig:
                    break
                nxt = max(elig, key=lambda x: (len(deps.get(x, set()) & c_set), blvl[x], -sizes.get(x, 0)))
                chunk.append(nxt)
                c_set.add(nxt)
                c_bytes += sizes.get(nxt, 0)
                wave_pool.discard(nxt)
                frontier |= (rdeps[nxt] & remaining)
                frontier.discard(nxt)

            cidx = len(chunks)
            chunks.append(chunk)
            for u in chunk:
                unit_to_chunk[u] = cidx
            assigned |= c_set
            remaining -= c_set

    # Compute raw chunk DAG and apply Hasse transitive reduction
    c_nodes = [f"Part{i:03d}" for i in range(len(chunks))]
    c_deps: dict[str, set[str]] = {c_nodes[i]: set() for i in range(len(chunks))}
    for i, ch in enumerate(chunks):
        for u in ch:
            for d in deps.get(u, ()):
                if d in unit_to_chunk and unit_to_chunk[d] != i:
                    c_deps[c_nodes[i]].add(c_nodes[unit_to_chunk[d]])

    red_cnt, red_map = compute_hasse_redundant_edges(c_nodes, c_deps)
    hasse_deps = {u: sorted(c_deps[u] - set(red_map.get(u, []))) for u in c_nodes}

    # Compute chunk wave depths
    c_wave: dict[str, int] = {}
    for i, u in enumerate(c_nodes):
        c_wave[u] = 0 if not hasse_deps[u] else 1 + max(c_wave[d] for d in hasse_deps[u])

    return {
        "num_chunks": len(chunks),
        "within_128_cap": len(chunks) <= max_chunks,
        "critical_path_waves": (max(c_wave.values(), default=0) + 1),
        "raw_edges": sum(len(v) for v in c_deps.values()),
        "hasse_edges": sum(len(v) for v in hasse_deps.values()),
        "hasse_pruned_edges": red_cnt,
        "chunks": [
            {
                "name": c_nodes[i],
                "wave": c_wave[c_nodes[i]],
                "unit_count": len(chunks[i]),
                "bytes": sum(sizes.get(u, 0) for u in chunks[i]),
                "hasse_imports": hasse_deps[c_nodes[i]],
            }
            for i in range(len(chunks))
        ],
    }


def compare_bundles(before_dir: Path, after_dir: Path) -> dict[str, Any]:
    """Compare two proof bundles side-by-side across DAG depth, coupling, intra-module flatness, and parallelism."""
    b = audit_bundle(before_dir)
    a = audit_bundle(after_dir)
    return {
        "before": b,
        "after": a,
        "deltas": {
            "file_count_delta": a["file_count"] - b["file_count"],
            "dag_waves_delta": a["dag_critical_path_waves"] - b["dag_critical_path_waves"],
            "hasse_redundant_delta": a["hasse_redundant_edges"] - b["hasse_redundant_edges"],
            "coupled_proof_imports_delta": a["heavy_coupled_to_proof_stack"] - b["heavy_coupled_to_proof_stack"],
            "intra_level0_ratio_delta": round(
                a["intra_module_avg_level0_ratio"] - b["intra_module_avg_level0_ratio"], 4
            ),
            "parallel_speedup_4j_delta": round(a["parallel_speedup_4j"] - b["parallel_speedup_4j"], 3),
            "parallel_speedup_8j_delta": round(a["parallel_speedup_8j"] - b["parallel_speedup_8j"], 3),
            "lean_guard_violations_delta": a["lean_guard_violations"] - b["lean_guard_violations"],
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Goldbach CI v4 Remote Parallel Compile & Replay Optimizer")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ab = sub.add_parser("audit-bundle", help="Audit a Lean 4 proof bundle's DAG, coupling, and parallelism")
    p_ab.add_argument("bundle_dir", type=Path)
    p_ab.add_argument("--lean-root", type=Path, default=None, help="Optional Lean package root for module names")

    p_ar = sub.add_parser("audit-receipts", help="Forensic classification of CI submission timeout receipts")
    p_ar.add_argument("status_json", type=Path)

    p_ow = sub.add_parser("optimize-waves", help="Compute exact global minimax lcm(8,4)-aligned wave balance")
    p_ow.add_argument("workload_json", type=Path)
    p_ow.add_argument("--files", type=int, default=112)
    p_ow.add_argument("--bands", type=int, default=3)

    p_cb = sub.add_parser("compare-bundles", help="Side-by-side before/after DAG & parallelism comparison")
    p_cb.add_argument("--before", type=Path, required=True)
    p_cb.add_argument("--after", type=Path, required=True)

    args = ap.parse_args()
    if args.cmd == "audit-bundle":
        res = audit_bundle(args.bundle_dir, lean_root=args.lean_root)
    elif args.cmd == "audit-receipts":
        res = audit_receipts(args.status_json)
    elif args.cmd == "optimize-waves":
        res = optimize_waves_from_workload(args.workload_json, n_check_files=args.files, n_bands=args.bands)
    elif args.cmd == "compare-bundles":
        res = compare_bundles(args.before, args.after)
    else:
        raise SystemExit("Unknown subcommand")
    print(json.dumps(res, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
