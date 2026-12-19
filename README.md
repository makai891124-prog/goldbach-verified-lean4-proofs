# Goldbach-Verified Lean 4 Formal Proofs Archive
# 远端内核严格验证的 Lean 4 形式化数学证明开源仓库

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-fc4f59e5-4B8BBE.svg)](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
[![Accepted Theorems](https://img.shields.io/badge/Upstream_Accepted-8_Theorem(s)-brightgreen.svg)](verifications/VERIFICATION_RECEIPTS.json)
[![Verified Modules](https://img.shields.io/badge/Lean_Modules-506_Files-success.svg)](lean/Conjectures/)
[![Kernel Axioms](https://img.shields.io/badge/Axioms-Standard_Lean_Only-purple.svg)](docs/TECHNICAL_ARCHITECTURE.md)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-orange.svg)](LICENSE)

> **Epistemic Discipline & Open-Source Integrity / 学术严谨性与开源诚实声明**
>
> **中文**：本仓库**仅收录**已经通过 [`Goldbach-Proofs/goldbach-proofs`](https://github.com/Goldbach-Proofs/goldbach-proofs) 远端独立内核评测流水线（CI v4 / `LECK`）完整编译验证、正式签发 `ACCEPTED` 裁决并合入上游主分支（`published_sha` 可公开溯源核验）的 Lean `v4.36.0` 形式化证明。所有证明均满足：**零 `sorry` / `admit`**、**零自定义公理**、**零 `native_decide` / `bv_decide`（全部有限计算证书均经由 Lean C++ 可信内核 `decide +kernel` 严格归约）**、**零元编程绕过**，仅依赖 Lean 4 标准三大基础公理 `[Classical.choice, Quot.sound, propext]`。
>
> **English**: This repository archives **exclusively** Lean `v4.36.0` formal proofs authored by **@makai891124-prog (`EVEGODMAN`)** that have passed full independent remote kernel verification (`ACCEPTED` by Goldbach CI v4 / `LECK`) and been published to [`Goldbach-Proofs/goldbach-proofs`](https://github.com/Goldbach-Proofs/goldbach-proofs) `main` with a publicly auditable `published_sha`. Every theorem herein contains **zero `sorry` / `admit`**, **zero custom axioms**, **zero `native_decide` / `bv_decide`** (all finite certificates reduce inside Lean's trusted C++ kernel via `decide +kernel`), and depends solely on Lean's three standard foundational axioms `[Classical.choice, Quot.sound, propext]`.

---

## 1. Remote-Verified Theorems Ledger / 远端验收形式化定理总表

- **Accepted Theorems / 已验收定理总数**: **8**
- **Verified `.lean` Modules / 验证通过模块文件数**: **506** (`39.15 MiB`)
- **Verified Benchmark Points / 远端结算总分**: **10,663 pts**
- **Machine-Readable Audit Ledger / 机器可读核验凭证**: [`verifications/VERIFICATION_RECEIPTS.json`](verifications/VERIFICATION_RECEIPTS.json)

| # | Task ID (`gap`) | Desk | Entry Module | Files (Size) | Points | Upstream Commit (`published_sha`) | Kernel Axioms | CI v4 Wall / Peak RSS |
| :-: | :--- | :--- | :--- | :-: | :-: | :-: | :--- | :-: |
| 1 | `L-mols-ten-uu-target-klein-three` | `mols-ten` | `Conjectures.MolsTen.UuTargetKleinThree` | 121 (5.87 MiB) | **1,633** | [`ca6b528b4e`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/ca6b528b4e5c0b6fe949d4c925ff2459aec20b0a) | `Classical.choice`, `Quot.sound`, `propext` | `3193.71s` / `3.22GiB` |
| 2 | `L-math-encyclopedia-bochner-riesz-higher` | `math-encyclopedia` | `Conjectures.MathEncyclopedia.BochnerRieszHigher` | 111 (10.10 MiB) | **1,222** | [`2b1ce7ead0`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/2b1ce7ead06694df7580edb5d470aa3c30c0b2af) | `Classical.choice`, `Quot.sound`, `propext` | `953.31s` / `16.18GiB` |
| 3 | `L-math-encyclopedia-bochner-riesz-three` | `math-encyclopedia` | `Conjectures.MathEncyclopedia.BochnerRieszThree` | 111 (10.10 MiB) | **1,222** | [`9e3f87d610`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/9e3f87d6102aed8f658f5da29495572fa60e336a) | `Classical.choice`, `Quot.sound`, `propext` | `958.41s` / `16.18GiB` |
| 4 | `L-math-encyclopedia-kakeya-all-dimensions` | `math-encyclopedia` | `Conjectures.MathEncyclopedia.KakeyaAllDimensions` | 114 (10.35 MiB) | **1,207** | [`e21d6b6ccc`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/e21d6b6cccfe9968522c73da3d478f71516027ae) | `Classical.choice`, `Quot.sound`, `propext` | `977.92s` / `16.21GiB` |
| 5 | `L-brownian-buried-points-frozen-targets` | `brownian-buried-points` | `Conjectures.BrownianBuriedPoints.FrozenTargets` | 8 (0.49 MiB) | **1,052** | [`691065e49c`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/691065e49c1291bd9dcf2167dbfa0e8fdde4711b) | `Classical.choice`, `Quot.sound`, `propext` | `62.59s compile + 29.88s replay` / `7.82GiB` |
| 6 | `L-math-encyclopedia-cuboid-polynomial-two` | `math-encyclopedia` | `Conjectures.MathEncyclopedia.CuboidPolynomialTwo` | 29 (1.59 MiB) | **1,480** | [`9a63ad8107`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/9a63ad81071966b5bdbeba815a8e459ead16ba72) | `Classical.choice`, `Quot.sound`, `propext` | `213.99s compile + 36.51s replay` / `2.52GiB` |
| 7 | `L-math-encyclopedia-weak-f-regular-localization` (`refute`) | `math-encyclopedia` | `Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112` | 11 (0.54 MiB) | **1,495** | [`e618ad07b8`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/e618ad07b8cba936efe988e24b4e871db893b7db) | `Classical.choice`, `Quot.sound`, `propext` | `185.89s compile + 552.93s replay` / `4.05GiB` |
| 8 | `L-triangle-log-saving-lx3` | `triangle-log-saving` | `Conjectures.TriangleLogSaving.Lx3` | 1 (0.11 MiB) | **1,352** | [`278b03065f`](https://github.com/Goldbach-Proofs/goldbach-proofs/commit/278b03065f510448fd7f85177b9ff8d00fc45508) | `Classical.choice`, `Quot.sound`, `propext` | `38.26s compile + 22.88s replay` / `1.26GiB` |

### Domain Coverage / 覆盖数学领域

**中文摘要**：
- **10 阶正交表与相互正交拉丁方 (MOLS(10)) (`mols-ten`)**：1 项远端验收定理（共 121 个 `.lean` 模块，**1,633** 分）— `Conjectures.MolsTen.UuTargetKleinThree`。
- **调和分析与几何测度论 (`math-encyclopedia`)**：3 项远端验收定理（共 336 个 `.lean` 模块，**3,651** 分）— `Conjectures.MathEncyclopedia.BochnerRieszHigher`, `Conjectures.MathEncyclopedia.BochnerRieszThree`, `Conjectures.MathEncyclopedia.KakeyaAllDimensions`。
- **交换代数与紧闭包理论（Hochster 问题 2：弱 $F$-正则局部化反例）(`math-encyclopedia`, `refute`)**：1 项远端验收反驳定理（共 11 个 `.lean` 模块 / 12,627 行，**1,495** 分，远端纯 `lean` 4 路并行编译仅 `185.89s` / 峰值 `1.44GiB` + `leck` 内核重放 `552.93s` / 峰值 `4.05GiB`）— `Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112`（基于 CC BY 4.0 论文数学思想的原创特征 $p=2$ 形式化：在 $A = \mathbb{F}_2[t]_{(t)}$ 上构造 4 维局部 Noether 整环 $R = B_{\mathfrak m}$，借显式首一正规形投影、模 $t$ 置换矩阵、块三角 Vandermonde 插值多项式 $P_H$、显式 Frobenius 迹与 Krull 交定理证得 $R$ 上每个理想紧闭，同时通过无 GCD 侧边核逆与 $q$ 步下降证得 $X^2 \in (I R_t)^\ast \setminus I R_t$）。
- **算术几何与代数数论（Sharipov 第二长方体多项式不可约性）(`math-encyclopedia`)**：1 项远端验收定理（共 29 个 `.lean` 模块 / 30,502 行，**1,480** 分，远端纯 `lean` 4 路并行编译仅 `213.99s` / 峰值 `1.45GiB` + `leck` 内核重放仅 `36.51s` / 峰值 `2.52GiB`）— `Conjectures.MathEncyclopedia.CuboidPolynomialTwo`（完全零 Magma、零外部公理自包含形式化：约化至亏格 2 曲线 $C$ 与亏格 5 曲线 $X$、四次域 $\mathbb{Q}[x]/(x^4+2x^3-1)$ PID 类数 1 与初等 2-Selmer 界、Kummer 曲面 8 次 Nullstellensatz 高度下降与 Mordell-Weil 有限生成、Cassels 核定理证明 $\operatorname{rank} J(\mathbb{Q})\le 1$，以及无奇点 3-进 Chabauty-Coleman 唯一性）。
- **有限域函数域数论与编码覆盖（$\mathbb{F}_2[X]$ 单幂平移不可约覆盖密度 $> 1/3 + c$）(`triangle-log-saving`)**：1 项远端验收定理（单文件 `114 KiB` / `2,336` 行，**1,352** 分，远端纯 `lean` 编译仅 `38.26s` / 峰值 `1.24GiB` + `leck` 内核重放仅 `22.88s` / 内核 `2.56s` / 峰值 `1.26GiB`）— `Conjectures.TriangleLogSaving.Lx3`（通过补齐特征 2 等次 `Part63` `S86MovingEstimates (ZMod 2)` 一致孪生素数渐近（突破经典 $\theta=1/2$ 筛法 $\lambda=4 \Rightarrow 0.223 < 1/3$ 瓶颈达到 $\lambda = 1 + \varepsilon$），结合 `Lx2` 奇异级数周期均值界与 Cauchy–Schwarz 二阶矩证得覆盖密度严格超过 $7/12 = 1/3 + 1/4$）。
- **平面布朗运动与随机拓扑 (`brownian-buried-points`)**：1 项远端验收定理（共 8 个 `.lean` 模块 / 9,568 行，**1,052** 分，远端纯 `lean` 并行编译仅 `62.59s` + `leck` 4 路重放仅 `29.88s`）— `Conjectures.BrownianBuriedPoints.FrozenTargets`（通过 4 波前沿并行 DAG 整合 Peano-Menger 弧分离、Borel 可测性、格子边界不可分与首击杀时 Wiener 香肠估界，证明单侧未触概率为 $O(r^2)$、双侧未触为 $o(r^2)$）。

**English Summary**:
- **Function-Field Number Theory & $\mathbb{F}_2[X]$ Covering (`triangle-log-saving`)**: 1 upstream-accepted theorem (single file `114 KiB` / `2,336` lines, **1,352** pts; remote compile `38.26s` / `1.24GiB` + `leck` replay `22.88s` / kernel `2.56s` / `1.26GiB`) — `Conjectures.TriangleLogSaving.Lx3` (closes equal-degree characteristic-2 `Part63` `S86MovingEstimates (ZMod 2)` uniform twin-prime asymptotic to beat the classical $\theta=1/2$ sieve wall and proves Hamming-distance-1 irreducible coverage density exceeds $7/12 = 1/3 + 1/4$ via Cauchy–Schwarz + singular-series mean).
- **Order-10 Orthogonal Arrays / MOLS(10) (`mols-ten`)**: 1 upstream-accepted theorem(s) (121 `.lean` files, **1,633** pts) — `Conjectures.MolsTen.UuTargetKleinThree`.
- **Harmonic Analysis & Geometric Measure Theory (`math-encyclopedia`)**: 3 upstream-accepted theorem(s) (336 `.lean` files, **3,651** pts) — `Conjectures.MathEncyclopedia.BochnerRieszHigher`, `Conjectures.MathEncyclopedia.BochnerRieszThree`, `Conjectures.MathEncyclopedia.KakeyaAllDimensions`.
- **Commutative Algebra & Tight Closure (`math-encyclopedia`, `refute`)**: 1 upstream-accepted refutation (11 `.lean` files / 12,627 lines, **1,495** pts; remote 4-lane compile `185.89s` / `1.44GiB` + `leck` replay `552.93s` / `4.05GiB`) — `Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112` (original characteristic-2 counterexample to localization of weak $F$-regularity / Hochster's Question 2, mathematically adapted from CC BY 4.0 English TeX sources).
- **Arithmetic Geometry & Algebraic Number Theory (`math-encyclopedia`)**: 1 upstream-accepted theorem(s) (29 `.lean` files / 30,502 lines, **1,480** pts; remote 4-lane compile `213.99s` / `1.45GiB` + `leck` replay `36.51s` / `2.52GiB`) — `Conjectures.MathEncyclopedia.CuboidPolynomialTwo` (self-contained irreducibility of Sharipov's second cuboid polynomial via explicit 2-descent, class-number-1 quartic field, Kummer-surface degree-8 Nullstellensatz height descent, Cassels kernel, and singularity-free 3-adic Chabauty-Coleman).
- **Planar Brownian Motion & Stochastic Topology (`brownian-buried-points`)**: 1 upstream-accepted theorem(s) (8 `.lean` files / 9,568 lines, **1,052** pts; remote pure-`lean` parallel compile `62.59s` + 4-lane `leck` replay `29.88s`) — `Conjectures.BrownianBuriedPoints.FrozenTargets`.

---

## 2. Kernel Engineering Innovations / Lean 4.36.0 内核级工程创新概览

在面向高复杂度组合设计（如 10 阶三层相互正交表 / MOLS(10) 16 点子块不可扩充性证书）与现代调和分析大规模形式化证明时，通用的策略脚本极易在 Lean 4 C++ 可信内核的 WHNF（弱头范式）归约器中触发指数级项展开或几十 GiB 的内存溢出。本仓库沉淀了一套可复用的内核级形式化证明工程方法论（完整技术细节参见 [`docs/TECHNICAL_ARCHITECTURE.md`](docs/TECHNICAL_ARCHITECTURE.md)）：

1. **消除 `> 64`-bit `Nat.casesOn` 在 `type_checker.cpp` 中的 GMP `mpz` 反字面量化爆炸**
   严格区分标量索引（`< 2^64`）与 `32,256`-bit（`224 × 144`-bit）宽位向量：仅对小标量使用 `strict`（`Nat.casesOn`）强制传值求值以阻断 `Expr.letE` 多次代换，绝不对超宽 `mpz` 字面量调用 `Nat.casesOn`，避免 C++ 内核构造 `Nat.succ (v - 1)` 破坏原生 GMP 位运算快路径。
2. **224 通道并行 SWAR 布尔多路复用器 `(M2, M3)`**
   针对成对顶层标记（Paired Top Marks）情形，在 `224 × 144`-bit 打包轮掩码字 `(Q0, Q1, Q2, Q3)` 上直接构造零分支的并行位掩码选择器 `m2Word` / `m3Word`，在 `O(1)` 次 GMP 位运算内同步完成全部 224 条 1-因子分解通道的剩余配对筛选与相容性检验。
3. **`2×2×2` 奇偶卦限（Parity-Octant）WHNF 缓存切片与对数深度平衡归约树**
   将远端等价类三元组按局部块或 `2×2×2` 奇偶性切分为约 `104–108` 个独立的 `CheckNNN.lean` 叶子模块，最大化单次 `decide +kernel` 调用内部 `iso` 与边界编码的 C++ WHNF 哈希缓存命中率，将单文件峰值内存稳定控制在 `~1.0–1.5 GiB`，并通过 `Join00..Join07` 二叉归约树在 `< 0.05s` 内完成顶层定理闭环。
4. **波前子树并行 DAG 切分（Wavefront Subtree-Growing DAG）与 Hasse 传递导入约简（面向远端 2h 纯 `lean` 编译 + 2h `leck` 重放预算）**
   针对 2,000+ 细粒度数学引理组成的现代调和分析与几何测度论大型证明（如高维/三维 Bochner-Riesz 球乘子猜想与全维数 Kakeya 猜想），摒弃传统 DFS 后序贪心分块产生的深度 `101` 串行链，将根别名基础设施隔离为 `2.5 KiB` 微型 `Part000.lean`，按有向依赖锥波前聚类打包为 `110–113` 个均衡模块并执行 Hasse 传递边约简，将 DAG 关键路径深度压缩至 **`16+1` / `18+1` 层并行波次**；配合远端 `tier=grh` 的 `8j/1t` 八核并发调度及逐声明白名单单行 `set_option maxHeartbeats 800000 in` / `set_option synthInstance.maxHeartbeats 80000 in`，在无任何本地构建缓存的纯 `lean` 裸编译环境中实现 **`> 4.2×` 端到端并行加速**。
5. **`lean_guard` 零妥协静态合规与多块无环 DAG 打包架构**
   所有提交包严格遵守单包 `<= 128` 文件、单文件 `<= 128 KiB`、总大小 `<= 16 MiB`、无孤立节点的有向无环导入图（DAG）规范，完全不依赖任何外部元编程插件或非标准编译参数。
6. **远端 CI v4 超时取证、`TURBO-DAG v4` 两级并行重放优化与开源 CLI 诊断工具**
   针对远端纯 `lean` 编译（`120/180 min`）与 `leck` 内核重放（`120/180 min`）时间红线，本仓库配套开源了零依赖自动化诊断与波次优化工具 [`tools/goldbach_ci_optimizer.py`](tools/goldbach_ci_optimizer.py) 及完整实测白皮书 [`docs/TIMEOUT_FORENSICS_AND_PARALLEL_OPTIMIZATION.md`](docs/TIMEOUT_FORENSICS_AND_PARALLEL_OPTIMIZATION.md)——涵盖 4 乘数 `hitMaskMul1` + `separateTop` + 惰性 `feasibleC`（实测纯 `lean.exe` 单核提速 **`1.824×`**，`317.96s → 174.36s`，7 条代数可靠性定理纯标准公理验证）、全局极小极大 `lcm(8,4)=8` 波次均衡（峰值长尾桶压降 **`29.4%–38.4%`**），以及实测 `leck` 两级并行重放发现（100% 扁平 `lvl0=1.00` 叶子配合 `-j 2 -t 2` 以 **`63.01s`** 净重放时间领先同 4 核 `-j 4 -t 1` 的 `88.69s` 达 **`1.408×`**，同时内存减半且热环境复用导入耗时仅 `0.02s`）。

---

## 3. Repository Layout / 仓库目录结构

```text
.
├── README.md                                  # 中英双语项目总览与远端验收台账
├── LICENSE                                    # Apache-2.0 开源许可证
├── lean-toolchain                             # Lean 版本锁定 (leanprover/lean4:v4.36.0)
├── docs/
│   ├── TECHNICAL_ARCHITECTURE.md                      # Lean v4.36.0 内核归约优化与形式化架构白皮书（双语）
│   └── TIMEOUT_FORENSICS_AND_PARALLEL_OPTIMIZATION.md # 远端 CI v4 超时取证、TURBO-DAG v4 与并行编译/重放实测白皮书
├── tools/
│   └── goldbach_ci_optimizer.py                       # 零依赖 DAG 审计、波次极小极大均衡与 --compile-profile 优化器
├── verifications/
│   └── VERIFICATION_RECEIPTS.json             # 远端 CI v4 / LECK 验收哈希、公理审计与性能画像台账
└── lean/
    ├── lean-toolchain                         # Lake 工程工具链配置 (leanprover/lean4:v4.36.0)
    ├── lakefile.toml                          # 独立 Lake 工程定义（锁定 Mathlib fc4f59e577fe）
    ├── lake-manifest.json                     # 确定性依赖锁文件
    └── Conjectures/                           # 经远端验证通过的形式化定理源码树
```

---

## 4. Verification & Cross-Project Reuse / 独立复现与跨项目引用指南

### Workflow A: Exact Upstream Replay on `Goldbach-Proofs/goldbach-proofs`（基于上游主仓精确复现）

Some theorems (such as MOLS(10) `UuTarget*` extensions) build directly atop shared verified base modules in [`Goldbach-Proofs/goldbach-proofs`](https://github.com/Goldbach-Proofs/goldbach-proofs) (e.g. `Conjectures.MolsTen.UuTargetKleinFour.{Far, FastCore, Top}`). To replay the exact upstream kernel check at any `published_sha`:

部分组合设计定理直接复用了上游主仓已验收的基础设施模块（例如 `Conjectures.MolsTen.UuTargetKleinFour` 的 `Far` / `FastCore` 等价类库）。如需在本地 1:1 复现任意已发布提交的内核检验：

```bash
git clone https://github.com/Goldbach-Proofs/goldbach-proofs.git
cd goldbach-proofs/lean
git checkout ca6b528b4e5c0b6fe949d4c925ff2459aec20b0a
lake exe cache get
lake build Conjectures.MolsTen.UuTargetKleinThree
```

To verify axiom hygiene in Lean `v4.36.0` (confirming only `[propext, Classical.choice, Quot.sound]`):

```lean
import Conjectures.MolsTen.UuTargetKleinThree
#print axioms Conjectures.MolsTen.UuTargetKleinThree
```

### Workflow B: Standalone Mathlib Modules & Cross-Project Overlay（独立编译与跨项目叠加复用）

Self-contained Mathlib4 modules under `lean/Conjectures/` can be built directly inside `lean/`:

对于仅依赖 `Mathlib` 的自包含模块，可直接在 `lean/` 目录下拉取 Mathlib 预编译缓存并构建；对于依赖上游 `Conjectures.*` 公共模块的证明，可将本仓库 `lean/Conjectures/` 直接叠加至任意同版本（`leanprover/lean4:v4.36.0`）工程中编译：

```bash
cd lean
lake exe cache get
lake build
```

---

## 5. Citation & License / 引用与开源协议

Released under the **Apache License 2.0** (see [`LICENSE`](LICENSE)), matching the upstream [`Goldbach-Proofs/goldbach-proofs`](https://github.com/Goldbach-Proofs/goldbach-proofs) ecosystem so researchers and automated theorem-proving teams can freely audit, benchmark, and build upon these formalizations.
