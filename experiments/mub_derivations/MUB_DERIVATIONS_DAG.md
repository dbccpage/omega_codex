# MUB Derivations Program DAG · Current State, Certified Spine, and Critical Path to $N(6) = 3$

**AuthorityEffect:** None

[Unified Monograph](paper.md) · [28-Claim Ledger](paper_claim_ledger.md) · [Machine-Readable DAG](derivations_dag.json) · [Attribution & Licenses](ATTRIBUTION_AND_LICENSES.md) · [Classification Dissection DAG](../product_paper_ripper/mub6_classification/2_dag.json) · [Historical `mub6` Roadmap](mub6/research/mub6_roadmap.md)

This document records the dependency graph of the `experiments/mub_derivations` research program after the merge of PRs [#848](https://github.com/dbccpage/omega_codex/pull/848), [#881](https://github.com/dbccpage/omega_codex/pull/881), [#892](https://github.com/dbccpage/omega_codex/pull/892), [#900](https://github.com/dbccpage/omega_codex/pull/900), [#901](https://github.com/dbccpage/omega_codex/pull/901), and [#903](https://github.com/dbccpage/omega_codex/pull/903) for the M5 edition. The baseline at `436db19bbf4a` includes the [three-seed replay](https://github.com/dbccpage/omega_codex/pull/943) and the [fourth seed and eight-ray Fourier proof](https://github.com/dbccpage/omega_codex/pull/945). Every node states what has been certified in Lean 4 (`v4.33.0`, 20 core-only `MUB.*` roots with `538` public theorems and standard Lean kernel `axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$), zero-float Rust, and exact Python, the **terms** (`holds_on`) on which each result has force, and the remaining steps required to establish $N(6) = 3$ ($N(6) < 4$) independently in this repository and extract `mub_derivations` into a standalone dual-language repository.

---

## 1. Executive Summary · Where We Stand on $N(6) = 3$

1. **Lower bound $N(6) \ge 3$ (`CERTIFIED_UNCONDITIONAL`):** Three mutually unbiased bases in $\mathbb C^6$ are constructed and verified unconditionally in core-only Lean and zero-float Rust via both $F_2 \otimes F_3$ / Tao's isolated $\mathbb Z[\zeta_6]$ triple $T_0$ (`MUB-01`, `MUB-19`, `MUB-23`) and the continuous two-circulant Szöllősi family (`MUB-02`, `MUB-05`).
2. **Imported Lean upper bound $N(6) \le 5$ (`CERTIFIED_IMPORTED_LEAN`):** The imported OpenAI formalization in [`Bounds.lean`](../../fm/lean/Math/Analysis/MutuallyUnbiased/Results/Bounds.lean) mechanized $N(6) \le 5$, while [`OpenAIFiniteBridge.lean`](../../fm/lean/MUB/OpenAIFiniteBridge.lean) (`MUB-19`) proves the finite bridges (`OWE-3527`, `OWE-4727`, `OWE-4822`, Entry 179 `0/64`) in core-only Lean.
3. **Strict agreement floor $m(T) > 1/6$ on every known $\mathbb C^6$ triplet (`CERTIFIED_ON_KNOWN_LOCI`):**
   - Any fourth basis vector $v$ unbiased to all 18 rays of a triplet $T$ satisfies $p_{Bj}(v) = 1/6$, forcing match probability $C_T(v) = \frac{1}{3}\sum_{B,j} p_{Bj}(v)^2 = 1/6$ (`MUB-04`, [`AgreementMargin.lean`](../../fm/lean/MUB/AgreementMargin.lean)).
   - At $T_0$, exact algebra and witness verification give $m(T_0) = (24 - \sqrt{6})/120 \approx 0.17958759 > 1/6$ (`MUB-01`, [`IsolatedWall.lean`](../../fm/lean/MUB/IsolatedWall.lean), [`isolated_wall.rs`](../../code/rust/math/mub/isolated_wall.rs)).
   - Across the entire continuous Szöllősi family (`T1-center-proof.zip` + hydrated `family-minimum.zip`), zero-float Rust and conditional Lean bridges certify $m(T) \ge E_- > \frac{6671528671451}{39062500000000} \approx 0.1707911 > \frac{1}{6}$ (`MUB-02`, `MUB-16`, [`t1_center_gram.rs`](../../code/rust/math/mub/t1_center_gram.rs), [`family_bounds.rs`](../../code/rust/math/mub/family_bounds.rs), [`CenterGramBridge.lean`](../../fm/lean/MUB/CenterGramBridge.lean)).
4. **Why only ONE classification or moduli-cover route is needed to close $N(6) < 4$:**
   - Exhaustive classification into the two checked loci would carry their measured floors to every triplet. A direct exclusion of every quartet also gives $N(6)=3$ together with the constructed triple. An exact global minimum additionally requires a lower bound on every triplet and a matching attained value.
   - The [seed 2312 replay](../product_paper_ripper/mub6_classification/1_README.md#replay-seed-2312) closed all 16 leaves and rejected an undersized leaf with the authors’ Python verifier. Independent Rust and Python identify the side branches on all 16 parent–child overlaps. Independent normal-form verdicts and the other 401 tree replays remain open.

---

Carroll’s forced-ray route excludes quartets on five CWT seed balls and two Fourier–Diţă tiles with entrywise collars. The Fourier-centered component box of radius 1/200 covers the collared parameter square $[-1/2048,1/2048]^2$. It would suffice globally to prove that every hypothetical quartet has at least one transition in the certified classes. Cárdenes Wuttig and Tindall supply a separate global computer-assisted proof. [CWT proof](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md) · [MUB-26 through MUB-28](paper_claim_ledger.md#mub-26--one-forced-ray-region-on-five-cwt-seeds) · [Proof tasks](manuscript/forced-rays/proof-tasks.md)

## 2. Program Dependency Graph

```mermaid
flowchart TD
    subgraph S1["1. Certified Constructive & Floor Spine (In-Repo Lean + Rust + Python)"]
        N_LOW["DAG-01: Constructive Triplets in C^6 (MUB-01, MUB-19, MUB-23) -> N(6) >= 3 [CERTIFIED]"]
        N_MARGIN["DAG-02: Agreement Margin Bridge (MUB-04) C_T(v)=1/6 vs m(T)>1/6 [CERTIFIED]"]
        N_T0["DAG-03: Isolated Tao Wall m(T_0) = (24 - sqrt(6))/120 > 1/6 (MUB-01, MUB-08) [CERTIFIED]"]
        N_FAM["DAG-04: Szollosi Center & Family Floor m(T) >= E_- > 1/6 (MUB-02, MUB-16) [CERTIFIED]"]
        N_EXC["DAG-05: 800-Corner & 225 Cross-Ratio Mod-24 Separation (MUB-06, PR #903) [CERTIFIED]"]
        N_TWOCIRC["DAG-06: Universal Odd-Dilation Two-Circulant & App. A.2 #3 (MUB-05, MUB-18) [CERTIFIED]"]
        N_OAI5["DAG-07: Imported OpenAI Upper Bound N(6) <= 5 & Core Bridges (MUB-19..MUB-24) [CERTIFIED]"]
        N_FW["DAG-08: Negative-Result Firewall R6/R7 = NOT_A_CERTIFICATE (MUB-09, MUB-25) [ENFORCED]"]
    end

    subgraph S2["2. Candidate Routes to Exhaustive Coverage (Need ANY ONE for N(6) = 3)"]
        CT_ACC["CT-01: CWT 2,775 Seed Index & 383,829-Cell Receipt Bookkeeping (MUB-03) [CERTIFIED]"]
        NEXT_CT1["NEXT-CT-1: Replay 1 of 402 CWT Subdivision Trees + Invalid-Leaf Rejection [EXACT GEOMETRY PASSED, INDEPENDENT NORMAL FORMS OPEN]"]
        NEXT_CT2["NEXT-CT-2: Replay All 402 CWT Trees + 383,829 Fourier-Shell Inequalities Locally [OPEN]"]
        NEXT_CT3["NEXT-CT-3: Certify CWT 4-Phase Reconstruction, Connectedness & Seed-Ball Cover [OPEN]"]

        J_PART["J-01: Jaswal 1,565 Survivor Set Partition Across 9 Lists (MUB-03) [CERTIFIED]"]
        OPT_J1["OPT-J-1: Optional Backup - Jaswal 8,630 Seed Cover & Clock Characterization [DEFERRED]"]

        RAY_SEED["RAY-SEEDS: one box for five CWT seed regions (MUB-26)"]
        RAY_FOURIER["RAY-FOURIER: eight-ray minimum and local transport (MUB-27)"]
        RAY_TILES["RAY-TILES: two products on each Fourier–Diţă tile (MUB-28)"]
        RAY_COVER["NEXT-RAY-COVER: one certified transition per quartet [OPEN]"]
        W_ENG["W-01: Zero-Float mub_n6_cover + Lean MUBN6Full & DitaTorus Replay (MUB-10, MUB-25) [CERTIFIED]"]
        NEXT_W1["NEXT-W-1: Close Roadmap G1 Parameterization Coverage + Full CoverCertificate [OPEN]"]
    end

    subgraph S3["3. Target Main Theorem in C^6"]
        N_EXH["GOAL-EXH: Exhaustive Triplet Coverage / Nonextension in C^6 (MUB-03) [OPEN GATE]"]
        N_MAIN["GOAL-N6-EQ-3: Maximum MUBs in C^6 is N(6) = 3 [TARGET]"]
    end

    subgraph S4["4. Companion Mathematical Frontiers (H^6, C^10, C^12->C^24)"]
        H_Q4["H6-01: Constructive Right-Quaternionic Quartet N_H(6) >= 4 (MUB-07) [CERTIFIED]"]
        H_CAT["H6-02: 384 Isolated Rays + 40,922-Interval Full v=iu Cover (MUB-07, MUB-17) [CERTIFIED]"]
        H_OPEN["H6-03: Opposite-Sign Circle Loci & Unclassified H^6 Unbiased Rays [OPEN]"]
        D10_STAB["D10-01: d=10 Stationary Wall 0.977554..., Clifford Stabilizer & d=12->24 Lift (MUB-08, MUB-13..15) [CERTIFIED]"]
    end

    subgraph S5["5. Standalone Dual-Repo Refactoring & Pre-Open Compliance"]
        REF_M5["REFAC-00: Unified Monograph, 25-Claim Ledger & 429-Row Disposition (M5) [COMPLETE]"]
        REF_DECOMP["REFAC-01: Decompose & Eliminate 0_, 1_, 2_ Folders into Clean mub_derivations Layout [COMPLETE]"]
        REF_PARITY["REFAC-02: Standalone Rust and Lean with verified Python retirements [PARTIAL]"]
        REF_WEB["REFAC-03: Literature Radar & JoeyT1994/NoFourMUBS MIT Notice [CODEX PROMPT 3]"]
    end

    N_EXC --> CT_ACC
    CT_ACC --> NEXT_CT1
    NEXT_CT1 --> NEXT_CT2
    NEXT_CT2 --> NEXT_CT3
    NEXT_CT3 --> CT_CHAIN["CWT cover and exclusion on every chart"] --> N_EXH

    N_TWOCIRC --> J_PART
    J_PART --> OPT_J1
    OPT_J1 -.-> J_CHAIN["Jaswal reduction and exclusion on every class"] -.-> N_EXH

    N_EXC --> W_ENG
    W_ENG --> NEXT_W1
    NEXT_W1 -.-> N_EXH

    RAY_SEED --> RAY_COVER
    RAY_FOURIER --> RAY_COVER
    RAY_TILES --> RAY_COVER
    RAY_COVER -.-> N_EXH

    N_LOW --> N_MAIN
    N_MARGIN -. classification route .-> N_EXH
    N_T0 -. classification route .-> N_EXH
    N_FAM -. classification route .-> N_EXH
    N_EXH --> N_MAIN
    N_FW -.-> N_EXH

    H_Q4 --> H_CAT
    H_CAT --> H_OPEN

    REF_M5 --> REF_DECOMP
    REF_DECOMP --> REF_PARITY
    REF_WEB --> REF_PARITY
```

---

## 3. Node Register · Accomplished Results, Terms (`holds_on`), and Open Gates

### 3.1 Certified In-Repo Mathematical Spine (`DAG-01` through `DAG-08`)

| Node ID | Ledger Refs | Status | Accomplished Evidence (Lean / Rust / Python) | Holds On (`Terms`) & Remaining Boundary |
| --- | --- | --- | --- | --- |
| `DAG-01` | `MUB-01`, `MUB-19`, `MUB-23` | `CERTIFIED` | [`OpenAIFiniteBridge.lean`](../../fm/lean/MUB/OpenAIFiniteBridge.lean), [`TensorComposition.lean`](../../fm/lean/MUB/TensorComposition.lean), [`TwoCirculant.lean`](../../fm/lean/MUB/TwoCirculant.lean), [`openai_bridge.rs`](../../code/rust/math/mub/openai_bridge.rs), [`mub_invariant_systems.py`](code/python/mub_invariant_systems.py) | Exact cyclotomic Gram identities over $\mathbb Z[\zeta_6]$ ($F_2 \otimes F_3$, `OWE-3527`) and unit-phase two-circulant constructions; proves $N(6) \ge 3$ unconditionally. |
| `DAG-02` | `MUB-04` | `CERTIFIED` | [`AgreementMargin.lean`](../../fm/lean/MUB/AgreementMargin.lean) (3 public thms), [`agreement.rs`](../../code/rust/math/mub/agreement.rs) | Finite Parseval identity on three orthonormal bases of $\mathbb C^6$ and strict gap $m(T) > 1/6$; converts any exhaustive triplet floor into $N(6) < 4$. |
| `DAG-03` | `MUB-01`, `MUB-08` | `CERTIFIED` | [`IsolatedWall.lean`](../../fm/lean/MUB/IsolatedWall.lean), [`IsolatedLocus.lean`](../../fm/lean/MUB/IsolatedLocus.lean), [`isolated_wall.rs`](../../code/rust/math/mub/isolated_wall.rs), [`published_ratios.rs`](../../code/rust/math/mub/published_ratios.rs), [`isolated_locus.rs`](../../code/rust/math/mub/isolated_locus.rs) | Exact Pure-State Wall $W = (88 + 3\sqrt{6})/100$ (`m(T_0) = (24 - \sqrt{6})/120 > 1/6`), 72 attaining rays, and 177-box first-quadrant rational cover (`0` unresolved leaves; global polynomial certificate checked in Rust). |
| `DAG-04` | `MUB-02`, `MUB-16` | `CERTIFIED` | [`CenterLocus.lean`](../../fm/lean/MUB/CenterLocus.lean), [`CenterGramBridge.lean`](../../fm/lean/MUB/CenterGramBridge.lean), [`t1_center_gram.rs`](../../code/rust/math/mub/t1_center_gram.rs), [`family_bounds.rs`](../../code/rust/math/mub/family_bounds.rs), [`center-integer.json`](../product_paper_ripper/one_equator_three_axes/evidence/center-integer.json) | Zero-float Bareiss + conditioning recovery of `T1-center-proof.zip` (`(861 - 38\sqrt{3})/4554`) and hydrated `family-minimum.zip` replay certifying $m(T) \ge E_- > 6671528671451 / 39062500000000 > 1/6$ across the continuous family. |
| `DAG-05` | `MUB-06` | `CERTIFIED` | [`ExceptionalCorners.lean`](../../fm/lean/MUB/ExceptionalCorners.lean) (33 public thms incl. PR #903 mod-24 phase-representative invariance), [`exceptional_corners.rs`](../../code/rust/math/mub/exceptional_corners.rs), [`8_checks.py`](../product_paper_ripper/mub6_classification/8_checks.py) | Exact corner invariant $R$ across all 800 corners of $F_6$ and $S_6$ (plus bridge matrix $F^T(e^{i\pi/3}, 1)$) and 225 cross-ratio $\mathbb Z/24\mathbb Z$ spectra separating Tao, two-circulant, and Fourier classes. |
| `DAG-06` | `MUB-05`, `MUB-18` | `CERTIFIED` | [`TwoCirculant.lean`](../../fm/lean/MUB/TwoCirculant.lean) (20 public thms), [`Compatibility/Tfqm/SzollosiLaurentPairing.lean`](../../fm/lean/Compatibility/Tfqm/SzollosiLaurentPairing.lean), [`two_circulant.rs`](../../code/rust/math/mub/two_circulant.rs), [`jaswal_appendix_a2.rs`](../../code/rust/math/mub/jaswal_appendix_a2.rs) | Universal odd integer dilation ($\forall m : \mathbb Z$ odd) on balanced $(3,3)$ character sums (extending Carroll's credited Prop. 9.12(b) proof) plus exact `Cyc24` check of Jaswal Appendix A.2 Exception #3. |
| `DAG-07` | `MUB-11`, `MUB-12`, `MUB-19`–`MUB-24` | `CERTIFIED` | [`Bounds.lean`](../../fm/lean/Math/Analysis/MutuallyUnbiased/Results/Bounds.lean) ($N(6) \le 5$), [`OpenAIFiniteBridge.lean`](../../fm/lean/MUB/OpenAIFiniteBridge.lean), [`PrimePowerOddChar.lean`](../../fm/lean/MUB/PrimePowerOddChar.lean), [`SmallDimensionMUB.lean`](../../fm/lean/MUB/SmallDimensionMUB.lean), [`TaoLaurentRing.lean`](../../fm/lean/MUB/TaoLaurentRing.lean), [`CombinatorialGluing.lean`](../../fm/lean/MUB/CombinatorialGluing.lean) | Imported 3,386-file OpenAI formalization establishing $N(6) \le 5$ in Lean plus core-only finite bridges (Entries 266 & 179, prime-power odd characteristic, small-dimension MUBs, universal Tao Laurent ring, zero-`opaque` combinatorial gluing). |
| `DAG-08` | `MUB-09`, `MUB-25` | `ENFORCED` | [`paper_claim_ledger.md`](paper_claim_ledger.md), [`mub6_roadmap.md`](mub6/research/mub6_roadmap.md), [`runtime_adapter.rs`](../../code/rust/sciences/physics/quantum_physics/mub/runtime_adapter.rs) | `R6` (truncated $L=2$ defect proxy) and `R7` (heuristic coordinate sampling) are permanently marked `NOT_A_CERTIFICATE` and refused by `runtime_adapter.rs`. |

### 3.2 Critical Path to $N(6) = 3$ (`CT-*`, `J-*`, `W-*`, and `GOAL-*`)

| Node ID | Route | Status | Exact Scope & Verification Target | Depends On |
| --- | --- | --- | --- | --- |
| `CT-01` | Route CT (Primary) | `CERTIFIED` | Audited all `2,775` seed IDs across 4 scopes (`balls.tsv`, `seed-summary.json`) and receipt totals for the `383,829`-cell Fourier shell (`fourier-shell.json`) in [`8_checks.py`](../product_paper_ripper/mub6_classification/8_checks.py). | `DAG-05` |
| `NEXT-CT-1` | Route CT | `PARTIAL` | The [seed 2312 replay](../product_paper_ripper/mub6_classification/1_README.md#replay-seed-2312) reproduces the upstream tree verdict and its negative control. Independent Rust and Python verify all 16 cell enclosures and 32 oriented center-side roots. At each center the exact unitary completion encloses all nine proposed corner entries within an entrywise error below 2⁻²². The controls reject a radius mutation, a geometric gap, a changed side phase, a reversed orientation and a changed completion entry. Both side roots now continue with their center orientation throughout each of the 16 child balls. The parent center identifies each labelled branch on its entire convex overlap. The published weighted-defect theorem gives whole-cell flatness for these labelled sides. Independent proofs of the 215 pattern inequalities remain open. [Side bridge](kits/seed-2312-fixed-cap/side-bridge.json) [Geometry and terms](../product_paper_ripper/mub6_classification/evidence/b2312/geometry.md) | `CT-01` |
| `NEXT-CT-2` | Route CT (Primary) | `OPEN` | Scale the local zero-float tree verifier across **all 402 subdivision trees** (`2,775` seed balls) and recompute the **383,829-cell Fourier shell** inequalities directly from the analytic bounds rather than reading the summary receipt. | `NEXT-CT-1` |
| `NEXT-CT-3` | Route CT (Primary) | `OPEN` | Mechanize or exact-certify the upstream analytic steps of Route CT (`2_dag.json` nodes `CT-reconstruction`, `CT-connected`, `CT-atlas`): 4-phase reconstruction away from $F_6$ and $S_6$, connectedness of the non-Tao Hadamard quotient, and finite seed-ball + Fourier chart coverage. | `NEXT-CT-2`, `DAG-05` |
| `J-01` | Route J (Backup) | `CERTIFIED` | Exact set-identity, disjointness, and range verification of Jaswal's `1,565` surviving IDs across the 9 deposited assembly lists (`jaswal-assembly-lists.zip`) in [`8_checks.py`](../product_paper_ripper/mub6_classification/8_checks.py). | `DAG-06` |
| `OPT-J-1` | Route J (Backup) | `DEFERRED` | Replay Jaswal's `8,630` seed cover records, local descent lemmas (`J-cover`), and order-3 clock characterization (`J-clock`). **Deferred** unless Route CT encounters an obstruction, because a single verified classification settles `GOAL-EXH`. | `J-01` |
| `W-01` | Route W (Internal) | `CERTIFIED` | Standalone Apache-2.0 zero-float interval certifier [`mub_n6_cover`](../../code/rust/math/mub_n6_cover/src/lib.rs) + isolated Lean reflection package [`MUBN6Full.lean`](../../fm/lean/MUB/MUBN6Full.lean) + six-seed `DitaTorus` replay receipt (`MUB-10`, `MUB-25`). | `DAG-05` |
| `NEXT-W-1` | Route W (Internal) | `OPEN` | Close Roadmap `G1` (the coverage reduction from arbitrary complex Hadamard pairs $(H_1, H_2)$ in $\mathbb C^6$ to the parameterized Diţă / Karlsson domain plus exceptional corners) and emit a complete `CoverCertificate` checked by `MUBN6Full` in Lean. | `W-01` |
| RAY-SEEDS | Forced rays | LOCAL | Each of the five whole-ball graphs has zero outside six-cliques. Two completing bases therefore have a cross overlap greater than $1/4$. Three color certificates also work on the original atlas bin streams. [Five-seed replay](manuscript/forced-rays/local-replacement/README.md) [MUB-26 receipts](kits/seed-2312-fixed-cap/README.md) | CWT whole-seed enclosures |
| RAY-FOURIER | Forced rays | LOCAL | Eight rays hit all 16 Fourier completions. Every mutual squared overlap avoids 1/6. [MUB-27 replay](kits/fourier-eight-rays/README.md) | Grassl’s Theorem 2 |
| RAY-TILES | Forced rays | LOCAL | Both closed tiles have projected four-dimensional ray covers and square-root-free overlap certificates. Two products are necessary and sufficient on each refined 64-direction graph. [MUB-28 replay](manuscript/forced-rays/local-replacement/region-pairs/README.md) | Pinned reflected and near-Fourier label covers |
| NEXT-RAY-COVER | Forced rays | OPEN | Prove that some transition of every hypothetical quartet lands in a certified chart. [Conditional landing theorem](manuscript/forced-rays/local-replacement/region-pairs/QuartetLanding.lean) | RAY-SEEDS, RAY-FOURIER, RAY-TILES |
| **GOAL-EXH** | Convergence gate | OPEN | A complete route supplies both exhaustive coverage of its comparison class and exclusion on that class. The direct route can certify one transition per hypothetical quartet. | GOAL-CT-CHAIN, NEXT-W-1, GOAL-J-CHAIN, or NEXT-RAY-COVER |
| `GOAL-N6-EQ-3` | Main complex dimension-six target | `TARGET` | The construction supplies three bases. A complete quartet exclusion supplies the upper bound. A quantitative global floor requires separate bounds and attainment. | `DAG-01`, `GOAL-EXH` |

### 3.3 Companion Frontiers (`H6-*`, `D10-*`) and Standalone Dual-Repo Track (`REFAC-*`)

| Node ID | Track | Status | Summary & Remaining Work |
| --- | --- | --- | --- |
| `H6-01` | $\mathbb H^6$ Frontier | `CERTIFIED` | Explicit right-quaternionic quartet in $\mathbb H^6$ ($N_{\mathbb H}(6) \ge 4$) verified in [`QuaternionicMUB6.lean`](../../fm/lean/MUB/QuaternionicMUB6.lean) (`7c1206f1...`) and [`quaternionic_quartet.rs`](../../code/rust/math/mub/quaternionic_quartet.rs) (`MUB-07`). |
| `H6-02` | $\mathbb H^6$ Frontier | `CERTIFIED` | Zero-float obstruction replay across all `384` isolated unbiased rays (`624` quadratic + `192` cubic + `192` sign-flip checks) plus `40,922`-interval full-circle `v = iu` compact cover in [`circles_compact_cover.rs`](../../code/rust/math/mub/quaternionic_obstructions/circles_compact_cover.rs) and [`MUBFullBridge`](../../fm/lean/MUB/MubBridge.lean) (`MUB-07`, `MUB-17`). |
| `H6-03` | $\mathbb H^6$ Frontier | `OPEN` | Certify remaining opposite-sign / mixed circle-pair families and classify unbiased rays in $\mathbb H^6$ outside the `384` isolated rays + `8` circles catalog to test whether $N_{\mathbb H}(6) = 4$. |
| `D10-01` | $\mathbb C^{10}$ & Higher-$d$ | `CERTIFIED` | 460-digit critical ray stationary score `0.9775543185...`, 77 PSLQ exclusions, and 72,000-element product Clifford census (0 nontrivial unitary fixers, 1 antiunitary involution $K = \mathrm{conj} \circ U$ with $\dim_{\mathbb R}\mathrm{Fix}(K)=10$) in [`DimensionTenStabilizer.lean`](../../fm/lean/MUB/DimensionTenStabilizer.lean), plus product ceilings, $\mathbb Z_6^2$ Weyl board cap (`WeylHeisenbergD6.lean`), and $d = 12 \to 24$ Pauli code lift (`MUB-08`, `MUB-13`–`MUB-15`). |
| `REFAC-00` | Dual-Repo Architecture | `COMPLETE` | Unified 7-part [`paper.md`](paper.md), 25-claim [`paper_claim_ledger.md`](paper_claim_ledger.md), [`ATTRIBUTION_AND_LICENSES.md`](ATTRIBUTION_AND_LICENSES.md), and 429-entry [`monograph_disposition.jsonl`](monograph_disposition.jsonl). |
| `REFAC-01` | Dual-Repo Architecture | `COMPLETE` | Recovered all 429 M5 entries and all 607 historical PIN entries from the topical collection. [Edition checker](inventory/check_decomposition_bijection.py) |
| `REFAC-02` | Dual-Repo Architecture | `PARTIAL` | The standalone Rust and Lean packages build outside Omega. Independent Python matches both Rust homes on the isolated wall and locus, three family archives, the finite bridge, Jaswal A.2, classification indices, the quaternionic catalog and 40,922 equal-sign circle scalar bounds. Remaining work includes the complete T1 center Gram bridge, circle matrix-witness regeneration in Python, the Diţă cover engine and historical numerical searches. [Paired calculations](code/python/check_parity.py) · [Source mirror](inventory/check_dual_home_parity.py) |
| `REFAC-03` | Literature and licenses | `COMPLETE` | [December radar](docs/literature_radar_2026_12.md) records the upstream releases, version and license checks. |

### Local certificate and shortest open route

The exact box hit on seeds 1912, 1923, 2206, 2312 and 2343 supplies cross overlap greater than $1/4$. Both projected covers have feasible denominator $D>8$. Both displayed products are edge-free on each refined 64-direction graph. The remaining global step of this route is universal landing for a single transition of every hypothetical quartet in a certified chart, with the shared intermediate-basis gauge. The CWT and Jaswal routes each require a complete reduction together with nonextension on every case the reduction uses. [Machine-readable terms and dependencies](derivations_dag.json)
