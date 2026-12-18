# Timeout Forensics & Remote Parallel Compile / Replay Optimization (Goldbach CI v4)
# 远端验证超时取证分析与并行编译 / 并行重放全链路优化白皮书（Goldbach CI v4）

> **Scope & Epistemic Transparency / 研究范围与实证声明**
>
> All single-core Lean `v4.36.0` compile timings, `leck` (`v0.3.7`) multi-mode kernel replay timings, algebraic soundness proofs (`TableSound.lean`, verified with standard Lean axioms `[propext, Classical.choice, Quot.sound]` only), and static DAG audits reported below were **empirically executed and measured**. Where full 112-file remote CI timelines are shown for historically superseded `mols-ten` bundles, they are explicitly labeled as **derived projections** anchored to actual CI v4 logs and measured A/B speedups.
>
> 本文档中所有 Lean `v4.36.0` 单核裸编译计时、`leck`（`v0.3.7`）五模式内核并行重放计时、`TableSound.lean` 代数等价可靠性证明（仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`）及静态 DAG 审计指标均为**真实工具链实测数据**；针对已由上游结题的 4 组 `mols-ten` 历史证明包给出的 112 文件全量远端耗时均明确标注为基于实测加速比与历史 CI v4 日志推导的**工程推算值**。

---

## 1. Remote CI v4 Server Resource Envelope & Hard Ceilings
## 1. 远端验证服务器资源画像与硬性红线

Remote Goldbach CI v4 runs **pure bare `lean` (`v4.36.0`)** compilation followed by independent kernel replay via **`leck`** (without any local build caches, native compilers, or `native_decide`/`bv_decide`):

| Resource / Constraint | `tier=standard` | `tier=grh` | CLI / Engineering Lever |
| :--- | :---: | :---: | :--- |
| CPU Cores / RAM | `4C / 32 GiB` | `8C / 64 GiB` | `--compile-profile {auto,8j1t,4j1t,2j1t,1j1t}` |
| Dependency Compile Cap | `90 min` (`5,400 s`) | `90 min` (`5,400 s`) | Zero redundant imports; Hasse transitive reduction |
| Source Compile Cap (`lean`) | `120 min` (`7,200 s`) | `180 min` (`10,800 s`) | `8j/1t` default on GRH (`auto` backs off on OOM) |
| Kernel Replay Cap (`leck`) | `120 min` (`7,200 s`) | `180 min` (`10,800 s`) | `4j/1t` inter-module default + `-t` intra-module DAG |
| Bundle Static Ceilings | `<= 128` files, `<= 128 KiB`/file, `<= 16 MiB` total, `<= 1,000` `maxHeartbeats`/file | Same | Audited offline via [`tools/goldbach_ci_optimizer.py`](../tools/goldbach_ci_optimizer.py) |

**Critical Asymmetry Discovered**: Even when a proof bundle clears `8j/1t` bare `lean` compilation comfortably (e.g., `~70 min`), `leck` replay defaults to `4j/1t` — cutting module concurrency in **half** (`2.0×` longer wall clock for pure `decide +kernel` certificates!) unless both kernel reduction work and module/intra-module DAG structure are explicitly co-designed for `4j/1t` and two-level `leck -j / -t` replay.

---

## 2. Complete Forensics of All 7 Timed-Out / Timeout-Prone Proof Bundles
## 2. 全部 7 组超时及准超时证明包根因取证总表

Auditing all `18` historical CI v4 submissions reveals **three distinct timeout archetypes** (plus two non-timeout early pipeline rejections: multi-option `set_option` syntax guard and one missing DAG import edge, both immediately resolved):

| Archetype | Affected Proof Bundle(s) | Submission ID(s) | Observed Failure / Bottleneck Telemetry | Root Cause Diagnosis | Status & Engineering Resolution |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **I. Kernel `mpz` Explosion (`compile_timeout` `7,200 s`)** | `UuTargetKleinOne` (`v1`)<br>`UuTargetKleinZero` (`v1`) | `f69988508b`<br>`3258acbf63` | `[16/121]` at `3,193–3,485 s`/file (`4j/1t`);<br>`[16/121]` at `2,846–3,248 s`/file (`4j/1t`) | `O(224)`-lane `foldPaired` + `Nat.casesOn` (`strict`) on `32,256`-bit GMP `mpz` literals de-literalized `Expr.lit` into `Nat.succ` trees (`~10.8×` slowdown) | Eliminated by branchless 224-lane SWAR `(M2, M3)` mux (`~10×` speedup) + `TURBO-DAG v4` (`1.824×`) + Minimax wave balance (`-38%` peak bucket) → **`~18–19×` combined speedup** |
| **II. `4j/1t` `LECK` Replay Asymmetry & Unbroken Symmetry** | `UuTargetCyclicZero` (`v2`)<br>`UuTargetCyclicOne` (`v2`)<br>`UuTargetKleinOne` (`v2`) | `1e049e4ce3`<br>`7120c66449`<br>`1c50ba2122` | `CyclicZero`: passed `125/125` `8j/1t` compile (`~70 min`), hit `[LECK 71/125]` at `302–344 s`/file (`~8,600 s` > `7,200 s`);<br>`CyclicOne`: `[65/125]` at `503–550 s`/file (`4j/1t`) | (1) `CyclicOne` searched **`786,628`** triples (`2.0×` redundant — missed axis `1 ↔ 2` swap in 8-element `spin × swap` quotient!);<br>(2) `spread36` 6-shift cascade + unguarded `32,256`-bit `megaD`/`megaPaired` on dead `compat == 0` lanes;<br>(3) `+31.6%` to `+55.0%` naive 8-band straggler skew & `100%` Compute/Proof coupling (`104–115` heavy leaves importing proof stack);<br>(4) nested `chain=2` decls (`lvl0=0.66–0.78`) limiting `leck -t` | Engineered **`TURBO-DAG v4`** (4-mul `hitMaskMul1`, O(1) `separateTop`, 3-shift `compatOfTop == 0` short-circuit, lazy axis-0 `feasibleC`, flat `lvl0=1.00` leaves, `lcm(8,4)=8` global minimax waves); **all 4 `mols-ten` gaps closed upstream**, toolkit generalized & published |
| **III. Bare-`lean` WHNF Heartbeat Timeout & Depth-101 Serial Chain** | `BochnerRieszHigher`<br>`BochnerRieszThree`<br>`KakeyaAllDimensions` | `115e043260` → `2f5e9d5a7c`<br>`d355e635be` → `1ca36bb00f`<br>`49599cb3b3` → `64b57e2d48` | Default `200,000`-heartbeat bare `lean` `whnf` timeout + DFS post-order packing creating depth-`101` serial import chain (`1.1×` parallelism) | Typeclass synthesis & WHNF reduction spikes in bare `lean` + greedy DFS packing destroying concurrency across `8j/1t` compile and `4j/1t` replay | **SOLVED & `ACCEPTED` ON CI v4** (`published_sha` `2b1ce7ead0`, `9e3f87d610`, `e21d6b6ccc`, **`3,651 pts`**): Wavefront Subtree-Growing DAG (`101 → 16+1 / 18+1` waves), Hasse reduction (`0` redundant edges), `8j/1t` compile `~27 min`, `4j/1t` `LECK` replay **`953–978 s` (`~16 min`, `0` backoffs)** |

### Static DAG Forensics Across Historical & Optimized Bundles (`tools/goldbach_ci_optimizer.py audit-bundle`)

| Bundle | Files | Critical Waves | Hasse Redundant Edges | Heavy Leaves Coupled to Proof Stack | Intra-Module `lvl0` Ratio (`max_chain`) | Simulated `4j` / `8j` Speedup (Eff.) | `lean_guard` Errors |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `KleinOne_v2` (historical) | 123 | 7 | 1 | `104 / 104` | `0.75` (`chain=2`) | `3.99× (99.8%)` / `7.96× (99.5%)` | 0 |
| `KleinZero_v1` (historical) | 121 | 7 | 1 | `104 / 104` | `0.78` (`chain=2`) | `3.99× (99.8%)` / `7.96× (99.5%)` | 0 |
| `CyclicOne_v2` (historical) | 125 | 8 | 1 | `113 / 113` | `0.66` (`chain=2`) | `3.99× (99.7%)` / `7.93× (99.2%)` | 0 |
| `CyclicZero_v2` (historical) | 125 | 8 | 1 | `105 / 105` | `0.72` (`chain=2`) | `3.99× (99.8%)` / `7.95× (99.3%)` | 0 |
| **`TURBO-DAG v4` Flat Leaf Architecture** | **112 leaves** | **3–4** | **0** | **`0 / 112`** (decoupled `TableDefs`) | **`1.00` (`chain=1`)** | **`3.99× (99.8%)` / `7.97× (99.6%)`** | **0** |
| **`BochnerRieszHigher` (ACCEPTED)** | 111 | **17** | **0** | `0 / 0` | `0.28` (`chain=15`) | `3.66× (91.5%)` / `5.75× (71.8%)` | **0** |
| **`BochnerRieszThree` (ACCEPTED)** | 111 | **17** | **0** | `0 / 0` | `0.28` (`chain=15`) | `3.66× (91.5%)` / `5.75× (71.8%)` | **0** |
| **`KakeyaAllDimensions` (ACCEPTED)** | 114 | **18** | **0** | `0 / 0` | `0.28` (`chain=15`) | `3.69× (92.2%)` / `5.73× (71.6%)` | **0** |

---

## 3. `TURBO-DAG v4`: Kernel Acceleration & Universal Soundness Proofs
## 3. `TURBO-DAG v4`：内核归约加速引擎与通用代数可靠性证明

To break the `4j/1t` `leck` replay wall without touching any untrusted tactics (`decide +kernel` only, zero `native_decide`/`bv_decide`), `TURBO-DAG v4` stacks **five orthogonal kernel optimizations**:

1. **4-Multiply `hitMaskMul1` (Halving `32,256`-Bit GMP Multiplies `8 → 4` + Eliminating 6-Stage `spread36`)**:
   Instead of running a 6-step shift-OR cascade `spread36` (or 8 separate multiplies) on `Q_s`, bitwise-OR the two 1-bit lane shifts **before** a single GMP `mpz_mul_ui` by `0xfffffffff` (`2^36 - 1`):
   ```lean
   def hitMaskMul1 (Q e0a e1a : Nat) : Nat :=
     Nat.mul 0xfffffffff
       (Nat.land (KTen.Gate.rep 144 224) (Nat.lor (Nat.shiftRight Q e0a) (Nat.shiftRight Q e1a)))
   ```
2. **O(1) `separateTop` Paired-Axis Pre-Filter**:
   Checks row/column disjointness of same-color top-mark pairs `(slot 0, slot 2)` and `(slot 1, slot 3)` in `< 10` scalar operations before touching any `32,256`-bit word.
3. **3-Shift `compatOfTop == 0` Short-Circuit**:
   Computes the 224-lane paired compatibility mask using 3 scalar shifts and returns `(0, 0)` immediately whenever `compat == 0`, completely skipping `32,256`-bit `megaPaired` and `m2Word`/`m3Word` construction on dead branches.
4. **Lazy Axis-0 `feasibleC` Disjointness Pre-Filter**:
   Before reconstructing 108-bit colorings or computing outer axes, tests axis-0 4-pair disjointness on small bitmasks, pruning infeasible candidates early.
5. **100% Flat Level-0 `PLift` Leaf Architecture (`lvl0 = 1.00, chain = 1`) + Pure-Compute Dual-Branch DAG Split**:
   - Every heavy `decide +kernel` obligation is emitted as an independent level-0 `PLift` declaration importing **only** pure-compute `Table` definitions (zero transitive imports of `Carrier`/`Transport`/`Close` proof stacks), allowing `lean` and `leck` to begin verifying all 112 heavy leaves at wave 1 while proof-stack modules compile in parallel on a separate branch!
   - Keeping per-declaration cost bounded (`target_cost ≈ 2,500`) prevents Lean C++ `type_checker::m_whnf_core_cache` (`std::unordered_map<expr, expr>`) from ballooning from `0.60 GiB` to `> 5.16 GiB` and thrashing CPU caches.

### Formal Axiom-Clean Soundness Verification (`TableSound.lean`)

All 7 universal algebraic equivalence theorems bridging `TURBO-DAG v4` back to the reference specification (`hitMaskMul1_eq`, `m2WordFast_eq`, `m3WordFast_eq`, `compatOfTop_eq`, `buildPaired_eq_storedPaired`, `storedDFast_eq`, `separateTop_of_paint`) compile cleanly under bare `lean v4.36.0` in **`7.67 s`** with **zero `decide +kernel`** and **strictly standard axioms**:

```text
'hitMaskMul1_eq'              depends on axioms: [propext, Classical.choice, Quot.sound]
'm2WordFast_eq'               depends on axioms: [propext, Classical.choice, Quot.sound]
'm3WordFast_eq'               depends on axioms: [propext, Classical.choice, Quot.sound]
'compatOfTop_eq'              depends on axioms: [propext, Quot.sound]
'buildPaired_eq_storedPaired' depends on axioms: [propext, Classical.choice, Quot.sound]
'storedDFast_eq'              depends on axioms: [propext, Quot.sound]
'separateTop_of_paint'        depends on axioms: [propext, Quot.sound]
```

---

## 4. Measured Benchmarks: Bare `lean v4.36.0` & Real `leck` Two-Level Parallel Replay
## 4. 实测性能基准：纯 `lean v4.36.0` 裸编译与 `leck` 两级并行重放

All measurements below were run on an identical `422`-line, `139`-`PLift` slice extracted directly from `UuTargetCyclicZero/Check000.lean` (`leanprover/lean4:v4.36.0`, bare `lean.exe`, and `leck v0.3.7` with `--fresh` cold artifact store).

### 4.1 Single-Core Bare `lean.exe` Compile A/B Progression

| Kernel Variant | Bare `lean.exe` Wall Time | Speedup vs Baseline `v2` | Kernel Reduction Delta |
| :--- | :---: | :---: | :---: |
| `Baseline v2` (submitted `1e049e4ce3`) | `317.96 s` | `1.000×` | — |
| `TURBO-U7` (wide-word `strict` removal + early `compat`) | `308.55 s` | `1.031×` | `-3.0%` |
| `TURBO-U4` (`8`-mul `hitMask` + `separateTop` + early `compat`) | `276.18 s` | `1.151×` | `-13.1%` |
| **`TURBO-DAG v4` (`CheckSliceFlat.lean`, `lvl0=1.00`, `4`-mul + lazy `feasibleC`)** | **`174.36 s`** | **`1.824×`** | **`-45.2%`** |
| `Table.lean` (`22.6 KiB`, pure compute defs) / `TableSound.lean` (soundness) | `7.23 s` / `7.67 s` | — | One-time shared cost |
| `CheckPart0..3.lean` (4 equal-cost parallel leaves) | `53.70 / 43.63 / 57.72 / 41.43 s` | `5.51×` max-leaf vs `v2` | `~5.5 s` cold import/file |

### 4.2 Real `leck` Five-Mode Parallel Kernel Replay Benchmark (`--fresh`)

Comparing **1 flat module (`CheckSliceFlat.olean`, `139` level-0 `PLift`s)** vs **4 split leaves (`CheckPart0..3.olean`)** under identical `4`-core ceiling:

| `leck` Mode | Target Layout | Total Wall (`prepare + verify`) | Pure `verify` Time | Pure Kernel Span (Max Thread) | Speedup vs `1j1t` `verify` | Effective Speedup vs `v2` (`317.96 s`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **`-j 1 -t 1`** | `CheckSliceFlat` (1 mod) | `190.92 s` (`15.09 + 175.80`) | `175.80 s` | `160.85 s` | `1.000×` | `1.809×` |
| **`-j 1 -t 2`** | `CheckSliceFlat` (1 mod) | `120.53 s` (`15.12 + 105.38`) | `105.38 s` | `90.75 s` | `1.668×` | `3.017×` |
| **`-j 1 -t 4`** | `CheckSliceFlat` (1 mod) | `89.20 s` (`15.65 + 73.52`) | `73.52 s` | `57.49 s` | `2.391×` | `4.325×` |
| **`-j 4 -t 1`** (CI v4 parity) | `CheckPart0..3` (4 mods) | `105.64 s` (`16.92 + 88.69`) | `88.69 s` | `63.17 s` (`+25.1 s` cold imp) | `1.982×` | `3.585×` |
| **`-j 2 -t 2`** (**CHAMPION**) | `CheckPart0..3` (4 mods) | **`77.55 s`** (`14.50 + 63.01`) | **`63.01 s`** | **`26.60 s` (wave 2 warm!)** | **`2.790×`** | **`5.046×`** |

### Key Architectural Discovery from `leck` Trace Spans (`-j 2 -t 2` Beats `-j 4 -t 1` by `1.408×` on the Same 4 Cores!)

Inspecting nanosecond worker spans in `leck`'s JSON trace reveals **why two-level `-j 2 -t 2` crushed `-j 4 -t 1` (`63.01 s` vs `88.69 s`, `-29.0%` verify time) while using half the memory**:

1. **Cold-Boot Contention vs Warm Environment Reuse**: In `-j 4 -t 1`, all 4 workers cold-deserialized `Mathlib + Table` simultaneously, paying `25.1–26.0 s` each (`4×` RAM footprint + memory-bandwidth contention). In `-j 2 -t 2`, only 2 workers cold-booted (`15.5 s` each), and on Wave 2 (`CheckPart2` and `CheckPart3`) both workers **reused their warm `Mathlib + Table` environment in `0.02 s`** (`1,250×` faster import!).
2. **Dynamic Intra-Module Straggler Absorption**: Because `TURBO-DAG v4` emits **100% flat level-0 `PLift` declarations (`lvl0 = 1.00, chain = 1`)**, `leck -t 2` parallelized `CheckPart2`'s heavy declarations across 2 threads (`26.60 s` vs `63.17 s` in `4j1t`) and verified the wave-2 theorem wrappers in `< 0.001 s`!
3. **Interleaved Declaration Ordering Bonus**: In `-j 1 -t 4`, `leck` partitions level-0 declarations across threads in deterministic chunks (`35, 35, 35, 34` decls taking `38.81 / 43.65 / 57.49 / 45.32 s`). Sorting flat declarations inside each leaf in **serpentine / interleaved cost order** flattens per-thread variance further (pushing `1j4t` pure kernel speedup from `2.80×` toward `~3.5×`).

---

## 5. Exact Global Minimax `lcm(8,4)=8` Wave Balancing & Derived Full-Bundle Projections
## 5. 全局极小极大 `lcm(8,4)=8` 波次均衡与全量证明包端到端耗时推算

Historical `104`-file 8-band static splits suffered `+31.6%` to `+55.0%` heaviest-bucket skew. Using `tools/goldbach_ci_optimizer.py optimize-waves` (exact global minimax DP over contiguous group bands aligned to `112 = 14 × 8 = 28 × 4` leaves):

| Workload | Groups / Triples | Old 104-File Max Bucket (Skew) | Minimax 112-File Max Bucket (Skew) | Peak Straggler Reduction | Derived `TURBO-DAG v4` `8j/1t` Compile | Derived `TURBO-DAG v4` `4j/1t` `LECK` | Derived `4j/2t` `LECK` (GRH 8C) |
| :--- | :---: | :---: | :---: | :-: | :-: | :-: | :-: |
| `UuTargetKleinOne` | `72 / 396,594` | `624,084` (`+53.7%`) | `386,638` (`+2.5%`) | **`-38.05%`** | `~39 min` (`~2,350 s`) | **`~76 min` (`~4,580 s`)** | `~43 min` |
| `UuTargetKleinZero` | `72 / 396,594` | `629,346` (`+55.0%`) | `387,630` (`+2.8%`) | **`-38.41%`** | `~39 min` (`~2,350 s`) | **`~76 min` (`~4,580 s`)** | `~43 min` |
| `UuTargetCyclicZero` | `131 / 396,642` | `584,372` (`+44.8%`) | `378,969` (`+1.1%`) | **`-35.15%`** | `~39 min` (`~2,335 s`) | **`~76 min` (`~4,550 s`)** | `~42.5 min` |
| `UuTargetCyclicOne` (w/ `2.0×` 8-sym quotient) | `237 → ~131` / `786,628 → ~396k` | `844,729` (`+31.6%`) | `596,581` (`+0.1%` pre-quotient) | **`-29.38%` (+`2.0×` sym)** | `~39 min` (`~2,350 s`) | **`~76 min` (`~4,550 s`)** | `~43 min` |

*Compare against historical `UuTargetCyclicZero` (`1e049e4ce3`): `~70 min` `8j/1t` compile and `~143 min` (`~8,600 s > 7,200 s`) `4j/1t` `LECK` timeout → now **well inside the `120 min` (`7,200 s`) ceiling with `> 44 min` safety margin even on `4j/1t`**!*

---

## 6. Remote CI v4 Server Utilization Playbook & CLI Optimizer Usage
## 6. 远端服务器算力吃满实战清单与开源优化工具使用指南

### 6.1 Five Mandatory Pre-Submission Rules

1. **Always Run `goldbach_ci_optimizer.py audit-bundle` Before Uploading**:
   ```bash
   python tools/goldbach_ci_optimizer.py audit-bundle lean/Conjectures/MolsTen
   python tools/goldbach_ci_optimizer.py compare-bundles --before old_bundle --after new_bundle
   python tools/goldbach_ci_optimizer.py optimize-waves workload.json --files 112 --bands 3
   python tools/goldbach_ci_optimizer.py audit-receipts status_dump.json
   ```
2. **Choose the Exact `--compile-profile`**:
   - Heavy SWAR / `decide +kernel` bundles (`~0.6–1.5 GiB`/worker) and Wavefront-packed analysis bundles (`waves <= 20`, `4j` eff `> 90%`, `8j` eff `> 70%`): use **`--compile-profile auto`** (`8j1t` on `GRH 8C/64GiB`, automatic backoff on OOM).
   - Memory-spiky monolithic `Mathlib` tactics (`> 7 GiB`/worker): pass **`--compile-profile 4j1t`** explicitly to prevent OOM thrashing and backoff penalties.
3. **For Combinatorial `decide +kernel` Proofs**:
   - Decouple `Table.lean` (pure `Nat` compute definitions) from proof stacks (`Carrier`/`Transport`/`Close`) so `heavy_coupled_to_proof_stack == 0`.
   - Emit **100% flat level-0 `PLift` leaves (`lvl0 = 1.00, chain = 1`)** in serpentine cost order, cap per-declaration `m_whnf_core_cache` working set (`target_cost ≈ 2,500`, RSS `~0.60 GiB`), and align leaf count to a multiple of **`lcm(8, 4) = 8`** (e.g., `112` leaves + `3` joins + `13` infra/proofs = `128` files).
4. **For Large Analysis / Algebra Proofs (`1,000+` Lemmas)**:
   - Never use linear/DFS greedy packing (depth `~100`). Apply **`wavefront_pack_dag`** (built into [`tools/goldbach_ci_optimizer.py`](../tools/goldbach_ci_optimizer.py)): isolate micro-root aliases (`Part000`, `~2.5 KiB`), grow self-contained dependency cones per wavefront (`<= 98 KiB`), and run **Hasse transitive import reduction** (`0` redundant edges) to compress critical depth to `~16–18` waves.
   - Add per-declaration single-line `set_option maxHeartbeats 800000 in` / `set_option synthInstance.maxHeartbeats 80000 in` ONLY on bare-`lean` hot spots (`<= 1,000` directives/file).
5. **Leverage Warm-Worker Two-Level `leck` Parallelism Locally & in CI**:
   - When verifying locally with `leck` (or when remote CI configures `-t > 1`), prefer **`-j (C/2) -t 2`** (e.g., `-j 2 -t 2` on 4 cores, `-j 4 -t 2` on 8 cores) over `-j C -t 1`: it halves peak memory, eliminates cold-boot `.olean` contention, reuses warm `Mathlib` environments in `0.02 s` across waves, and dynamically absorbs per-module straggler skew.
