# Technical Architecture: Kernel-Level Lean 4.36.0 Engineering for Large-Scale Certificates & Analysis
# 技术架构白皮书：面向大规模组合证书与分析学证明的 Lean 4.36.0 内核工程

This document details the Lean `v4.36.0` kernel reduction physics, parallel SWAR bit-vector synthesis, WHNF cache partitioning, and static guard packaging engineered for the verified proofs in this repository.

本文档系统阐述本仓库在攻克高复杂度组合不存在性证书（如 10 阶相互正交拉丁方 MOLS(10) 子结构阻断）与现代分析学形式化定理过程中建立的 Lean `v4.36.0` C++ 可信内核级优化架构。

---

## Currently Archived Upstream-Verified Targets / 当前已归档远端验收目标

- `Conjectures.MolsTen.UuTargetKleinThree` (`L-mols-ten-uu-target-klein-three`, **1,633 pts**, `121` files, upstream [`ca6b528b4e`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/ca6b528b4e5c0b6fe949d4c925ff2459aec20b0a))
- `Conjectures.MathEncyclopedia.BochnerRieszHigher` (`L-math-encyclopedia-bochner-riesz-higher`, **1,222 pts**, `111` files, upstream [`2b1ce7ead0`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/2b1ce7ead06694df7580edb5d470aa3c30c0b2af))
- `Conjectures.MathEncyclopedia.BochnerRieszThree` (`L-math-encyclopedia-bochner-riesz-three`, **1,222 pts**, `111` files, upstream [`9e3f87d610`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/9e3f87d6102aed8f658f5da29495572fa60e336a))
- `Conjectures.MathEncyclopedia.KakeyaAllDimensions` (`L-math-encyclopedia-kakeya-all-dimensions`, **1,207 pts**, `114` files, upstream [`e21d6b6ccc`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/e21d6b6cccfe9968522c73da3d478f71516027ae))

---

## 1. Lean 4.36.0 C++ Kernel `Nat` Reduction Physics & Avoiding GMP `mpz` De-Literalization
## 1. Lean 4.36.0 C++ 内核自然数归约机制与消除超宽 GMP `mpz` 反字面量化陷阱

### English
When `lean_guard` rightly prohibits `native_decide` and `bv_decide` (so that untrusted compiler code generation and external SAT certificates cannot bypass the Lean kernel), finite combinatorial certificates must reduce inside Lean's C++ kernel (`src/kernel/type_checker.cpp`) via `decide +kernel`. Two subtle performance hazards govern C++ kernel WHNF reduction:

1. **Exponential `Expr.letE` Inlining (`O(3^N)` / `O(2^d)` Blowup)**:
   In Lean's kernel WHNF reducer, `let x := e; body` substitutes `e` into every occurrence of `x` without call-by-value sharing unless forced. Nested helper chains such as an 8-level halving bit-fold (`foldHalf` referencing `w` twice at 8 shift widths `18432 -> 144`) or per-lane accumulators referencing pair projections `.1` and `.2` cause `2^8 = 256×` to `3^N` redundant re-evaluations of expensive upstream terms.
2. **The `> 64`-bit `Nat.casesOn` GMP `mpz` De-Literalization Trap**:
   To force call-by-value evaluation in the kernel, one defines a strict binder:
   ```lean
   def strict {α : Type} (x : Nat) (f : Nat → α) : α :=
     Nat.casesOn x (f 0) (fun n => f (Nat.succ n))
   ```
   Because `Nat.casesOn` must inspect the head constructor of `x`, the kernel reduces `x` to an atomic `Expr.lit (Literal.natVal v)` **once** before entering `f`, while `strict_eq : strict x f = f x` holds in one line (`cases x <;> rfl`) for soundness proofs!
   **However**, when `v` exceeds `64` bits (such as our `32,256`-bit = `224 × 144`-bit SWAR words backed by GMP `mpz`), `Nat.casesOn` binds the predecessor `n := v - 1` and passes `Expr.app (Expr.const ``Nat.succ []) (Expr.lit (v - 1))` into `f`! That de-literalizes the raw `mpz` literal into a `Nat.succ` application tree, breaking immediate `Expr.lit` fast-paths in subsequent bitwise operations and inflating memory pressure.

**Architectural Rule**: Apply `strict` (`Nat.casesOn`) **exclusively** to small `<= 64`-bit scalar indices (`e0..e3 < 36`, `lane_i < 224`, matching indices `u0..u3`, and boolean emptiness flags), and **never** pattern-match via `Nat.casesOn` on multi-kilobit packed SWAR words.

### 中文详解
在禁用 `native_decide` 与 `bv_decide` 的严格内核审计标准下，所有有限组合证书必须通过 `decide +kernel` 在 Lean 4 的 C++ 内核（`type_checker.cpp`）中完成归约。我们在实战红蓝对抗中揭示并解决了两个核心物理瓶颈：

1. **`Expr.letE` 惰性代换导致的指数级重复求值**：
   Lean 内核在处理 `let x := e; body` 时直接将表达式 `e` 代入 `x` 的每一处引用而不做传值共享。若函数对参数引用两次并嵌套 `d` 层（例如 8 层对折位归约 `foldHalf` 或逐通道折叠 `foldPaired`），上游昂贵的图同构与边界计算会被重复求值 `2^8 = 256` 倍乃至 `3^N` 倍。
2. **`> 64`-bit 超宽整数上的 `Nat.casesOn` 反字面量化陷阱**：
   利用 `Nat.casesOn` 构造的 `strict x f` 算子能够迫使内核在进入 `f` 之前将标量 `x` 一次性归约为字面量，同时在可靠性证明中仅用一行 `cases x <;> rfl` 即可无损消去。**但对于超过 64 位的超宽 GMP `mpz` 字面量（如 `32,256`-bit 打包位向量）**，`Nat.casesOn` 在展开非零分支时会构造显式的 `Nat.succ (Expr.lit (v - 1))` 应用节点，从而破坏底层 `Expr.lit` 原生 GMP 位运算快路径并引发内存暴涨。

**工程铁律**：仅对 `< 2^64` 的小标量索引（标准边编号 `e0..e3 < 36`、通道号 `lane_i < 224` 等）施加 `strict` 传值绑定；对于 `32,256`-bit 宽位向量，采用全程无分支的并行 SWAR 位运算流水线保持纯 `Expr.lit` 形态。

---

## 2. 224-Lane Parallel SWAR Boolean Multiplexer `(M2, M3)` over Packed Wheel Masks
## 2. 基于打包轮掩码的 224 通道并行 SWAR 布尔多路复用器 `(M2, M3)`

### English
In the order-10 three-layer orthogonal array (`MOLS(10)`) refutation pipeline for 16-point double-U blocks (`klein3`, `klein0`, `klein1`, `cyclic0`, `cyclic1`):
- Removing the 4×4 `UU` core leaves a `6 × 6` residual grid ($K_{6,6}$, 36 edges). Each 1-factorization wheel shape `k ∈ {0, 1, 2, 3}` admits at most `224` valid 4-tuples of pairwise-disjoint perfect matchings.
- Packing `224` lanes at a `144`-bit stride (`4 × 36`-bit sub-lanes) yields `32,256`-bit words where every candidate wheel witness is tested simultaneously in single-instruction-multiple-data within a register/GMP-word (**SWAR**).
- When all 4 top marks on an axis carry **distinct** symbols (`0, 1, 2, 3`, as on all three axes of `klein3` and the non-paired axes of `klein0`/`klein1`/`cyclic0`/`cyclic1`), each top slot pins one unique matching stripe directly (`megaDistinct`).
- When an axis carries **paired** top marks (two top cells of symbol `0` and two of symbol `1`), two matchings are pinned by `(e0a, e1a)` while the remaining two matchings `{M2, M3}` form an unordered complementary pair per lane. Instead of looping over `224` lanes to extract `{M2, M3}`, we precompute four `32,256`-bit wheel-slot words `Q0, Q1, Q2, Q3` (`qWord k s`) and broadcast `36`-bit lane hit masks `h_s := hitMask Q_s e0a e1a` (`0xfffffffff` in lane `i` iff `Q_s` contains `e0a` or `e1a`, else `0`). The exact complementary pair `(m2Word, m3Word)` across **all 224 lanes simultaneously** is selected by two branchless boolean multiplexers:
  $$M_2 = (Q_0 \wedge \neg h_0) \;\vee\; (Q_1 \wedge h_0 \wedge \neg h_1) \;\vee\; (Q_2 \wedge h_0 \wedge h_1)$$
  $$M_3 = (Q_3 \wedge \neg h_3) \;\vee\; (Q_2 \wedge h_3 \wedge \neg h_2) \;\vee\; (Q_1 \wedge h_3 \wedge h_2)$$
  Soundness (`m2Word_bit`, `m3Word_bit`) reduces cleanly to bitwise case analysis on the distinctness of the 4 disjoint matchings hitting `e0a ≠ e1a`.

### 中文详解
在 MOLS(10) 16 点双 U 子块不可扩充性证明中，去除 4×4 核心区后剩余 $K_{6,6}$ 二部图（36 条边），每种 1-因子分解轮型至多包含 `224` 组两两不相交的完美匹配四元组。我们将 `224` 条通道按 `144`-bit 步长打包为 `32,256`-bit 超宽字：
- **异色四顶标通道（Distinct Top Marks）**：四个顶层槽位分别锁定四个不同符号（如 `klein3` 的全部三轴），直接通过 `megaDistinct` 与 `Gate.swar` 并行判定 224 条通道的存活掩码。
- **成对顶标通道（Paired Top Marks）**：当某一坐标轴的 4 个顶层格点呈现两对同色标记时，`(e0a, e1a)` 锁定两条匹配，其余两条匹配 `{M2, M3}` 在不同通道中落入不同槽位。我们摒弃了高开销的逐通道拆包循环，预编码四个 `32,256`-bit 全局槽位字 `Q0..Q3`，构造 36 位广播命中掩码 `h_s = hitMask Q_s e0a e1a`，通过上式所示的无分支布尔多路复用公式，仅用常数次大整数位与/位或/异或运算，一次性在全部 224 条通道内并行选出剩余配对 `(m2Word, m3Word)` 并完成交叉检验！

---

## 3. `2×2×2` Parity-Octant WHNF Cache Slicing & Logarithmic Reduction Tree
## 3. `2×2×2` 奇偶卦限 WHNF 缓存切片与对数深度归约树

### English
1. **Per-File WHNF Locality**: During a single `by decide +kernel` proof, Lean's C++ `type_checker` caches WHNF reductions in memory. Grouping canonical far-region triples `(i, j, k)` into `~104–108` balanced leaf modules (`Check000.lean` .. `Check103.lean`, or `2×2×2` parity octants over `(i, j, k)`) maximizes repeated hits on shared pair-isomorphism lookups `iso i j` and `boundDistinct`/`boundPaired` tables while bounding each leaf worker's peak RSS to `~1.0–1.5 GiB` under `4j/1t` parallel compilation.
2. **Avoiding `m_whnf_core_cache` Hash-Table Thrashing & `8j/1t` Compile vs `4j/1t` `leck` Asymmetry**:
   Lean's C++ kernel maintains an unbounded `std::unordered_map<expr, expr>` (`m_whnf_core_cache`) per `type_checker` instance (created fresh per declaration). Coalescing too many rows into coarse declarations swells `m_whnf_core_cache` from `0.60 GiB` to `> 5.1 GiB`, triggering severe CPU cache thrashing; keeping fine-grained `target_cost = 2500` `PLift` slices preserves `0.60 GiB` working sets while zero-allocation arithmetic reductions (replacing 6-level `spread36` shifts with a single GMP `mpz_mul_ui` `Nat.mul 0xfffffffff`, plus early 3-shift `compat == 0` short-circuiting before `32,256`-bit `megaD`/`megaPaired` evaluation) and minimax cost-balanced `28 × 4` leaf buckets keep `4j/1t` `leck` replay well within the 7,200s budget.
3. **Zero-Overhead Tree Assembly**: Leaf theorems export compact interval propositions `Region lo hi`, merged across intermediate join modules (`Join00..Join07`) and unified at the frozen theorem entry point in `< 0.05s` kernel time.

### 中文详解
1. **内核 WHNF 缓存局部性最大化**：Lean C++ 内核在单次 `decide +kernel` 检验期内维护内存级 WHNF 归约哈希表。通过将远端等价类三元组切分为约 `104–112` 个均衡叶子模块（`Check000..Check111`）或按 `(i, j, k)` 的 `2×2×2` 奇偶卦限聚类，同一模块内的三元组高度共享二元同构表 `iso i j` 与边界编码结果，在 `4j/1t` 并发调度下将单进程峰值内存严格压制在 `~0.60–1.5 GiB`。
2. **规避 `m_whnf_core_cache` 哈希抖动与 `8j/1t` 编译 vs `4j/1t` `leck` 重放非对称瓶颈**：实测表明，将过多行合并至单个巨型 `PLift` 声明会导致 C++ 内核无界哈希表 `m_whnf_core_cache` 膨胀至 `> 5.1 GiB` 并引发严重哈希冲突抖动；反之，保持细粒度 `target_cost = 2500` 切片（内存恒定 `~0.60 GiB`），结合零堆分配算术加速（以单条 GMP `mpz_mul_ui` 指令 `Nat.mul 0xfffffffff` 替代 6 层 `spread36` 移位树，并在计算 `32,256`-bit `megaD`/`megaPaired` 前插入 3 次移位的 `compat == 0` 早停短路）与全局极小化极大负载均衡分桶（对齐 `4j/1t` `leck` 波次），可在零堆分配开销下显著压缩重放墙钟耗时。
3. **对数深度汇总**：叶子模块输出的区间命题 `Region lo hi` 经由 `Join` 二叉归约树合并，最终在顶层入口定理文件中以 `< 0.05s` 的内核耗时完成与冻结命题签名的精确合一。

---

## 4. Wavefront Subtree-Growing Parallel DAG & Bare-`lean` `8j/1t` Optimization (2h Compile + 2h `leck` Replay Budgets)
## 4. 波前子树并行 DAG 切分、Hasse 传递约简与纯 `lean` 八核并发优化（面向远端 2 小时编译 + 2 小时 `leck` 重放预算）

### English
Remote verification servers (`Goldbach CI v4`) enforce a strict **7,200-second (2-hour) compile budget** and a **7,200-second (2-hour) `leck` kernel replay budget** in a clean, cache-free Lean `v4.36.0` environment invoking bare `lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072` (without reading project-level `lakefile.toml` `leanOptions`). For large-scale Harmonic Analysis and Geometric Measure Theory developments (`BochnerRieszHigher`, `BochnerRieszThree`, `KakeyaAllDimensions`, spanning `2,044` to `2,127` fine-grained mathematical units):

1. **Collapsing Critical-Path Depth (`101` Serial Levels → `16+1` / `18+1` Parallel Waves)**:
   Naive DFS postorder chunking produces an almost completely linear chain (critical-path depth `101` across `102` chunks), leaving 7 of 8 CPU cores idle under `8j/1t` scheduling. Instead, we isolate the shared namespace setup into a `2.5 KiB` micro-root `Part000.lean` (`0.04 MiB` `.olean`), then pack each wavefront of ready units by growing self-contained dependency cones (`<= 98 KiB` raw body per chunk) and applying **Hasse transitive import reduction** on the resulting chunk DAG. This compresses critical-path depth to **`16+1`–`18+1` waves** with wave widths up to `12` concurrent modules, saturating all 8 workers on `tier=grh` (`8j/1t`) and cutting per-worker `.olean` import RSS to `0.67–2.32 GiB`.
2. **Bare-`lean` Heartbeat Envelope Compliance**:
   Because bare `lean` defaults to `maxHeartbeats = 200000` and `synthInstance.maxHeartbeats = 20000` (and Hasse import pruning alters Mathlib typeclass discrimination-tree traversal orders), heavy `ContinuousLinearMap` / Hölder space synthesis requires explicit per-declaration budgets. Injecting single-line whitelisted directives (`set_option maxHeartbeats 800000 in` and `set_option synthInstance.maxHeartbeats 80000 in` on separate lines before each top-level declaration) guarantees deterministic elaboration under bare `lean` while passing static `lean_guard` line-anchored audits with zero warnings.
3. **Full-AST Cross-Module Dependency Closure Verification**:
   Every cross-unit identifier reference is statically scanned against exported symbol tables prior to chunk packing so no manual theorem repair can introduce an undeclared cross-chunk edge when waves compile concurrently out-of-DFS-order.

### 中文详解
远端评测服务器（`Goldbach CI v4`）在完全无本地缓存的纯 Lean `v4.36.0` 环境中运行裸编译器 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072`（不加载本地 `lakefile.toml` 中的 `maxHeartbeats`），并施加严格的 **7,200 秒（2 小时）编译时限**与 **7,200 秒（2 小时）`leck` 独立内核重放时限**。针对包含 `2,044–2,127` 个细粒度引理模块的现代调和分析与几何测度论证明（高维/三维 Bochner-Riesz 猜想与全维数 Kakeya 猜想），我们构建了三层并行化与确定性工程保障：

1. **波前子树聚类与 Hasse 传递导入约简（关键路径深度 `101` → `16+1` / `18+1` 层）**：
   传统的 DFS 后序贪心打包会生成深度达 `101` 的近似单链结构，导致 `8j/1t` 八核服务器 7 个核心空转。我们将公共命名空间别名剥离为仅 `2.5 KiB` 的微型根节点 `Part000.lean`（产物仅 `0.04 MiB`），随后按就绪波前生长自包含依赖锥分块，并对块间导入图执行 **Hasse 传递约简**，将关键路径压缩至 `16+1` 至 `18+1` 个并行波次（单波并发宽度达 `8–12`），充分跑满 `tier=grh` 八核并发通道，同时将单进程峰值内存降至 `0.67–2.32 GiB`。
2. **裸 `lean` 编译环境下的白名单单行心跳包络**：
   针对裸 `lean` 默认 `200,000` 心跳与 `20,000` 类型类合成心跳限制，以及传递导入精简后 Mathlib 类型类搜索树路径变化，在每个顶层声明前按独立单行注入白名单指令 `set_option maxHeartbeats 800000 in` 与 `set_option synthInstance.maxHeartbeats 80000 in`，既严格符合 `lean_guard` 逐行正则审计，又消除了高阶连续线性映射空间（`E →L[ℝ] E →L[ℝ] ℝ`）上的确定性超时。
3. **全量 AST 跨模块符号闭包预检**：
   在波前分块前对全部 `2,127` 个单元执行导出符号表与跨单元引用静态闭包扫描，确保在高度乱序并发波次编译下零隐式跨块漏边。

---

## 5. `lean_guard`-Compliant Multi-Chunk DAG Packaging
## 5. 符合 `lean_guard` 安全审计的多分块无环 DAG 打包规范

Every proof bundle archived in this repository satisfies strict static and kernel verification invariants:
- **Bundle Topology**: Acyclic import DAG rooted at `lean/Conjectures/<Problem>/<Theorem>.lean`, `<= 128` `.lean` files per bundle, `<= 128 KiB` per file, `<= 16 MiB` total source footprint, with 100% helper reachability.
- **Trusted Kernel Boundary**: Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, custom `@[tactic]` extensions, or `Lean.Meta` / `Lean.Elab` imports.
- **Foundational Axiom Footprint**: `#print axioms` reports exclusively `[Classical.choice, Quot.sound, propext]`.
