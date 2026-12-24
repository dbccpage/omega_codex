# Lean evidence for the TFQM fermion-sign stage

The 41 stage records cite 27 Lean source paths. Omega now carries all 27 at their TFQM paths, together with the Wilson–Dirac module imported by the strong-coupling area-law file. The 27 cited sources, the Wilson–Dirac source and all 22 available contract companions have the same Git blobs as TFQM at `be848a5c3858ec1babe9201464bfc3cb66a2413a`. The map lists each source digest, import, DAG citation and matching receipt. [Source and receipt map](fermion_sign_lean_map.json) · [Paper and claim ledger](../../../../atlas/archive/fermion_sign_on_finite_graphs/README.md)

## What the receipts establish

Twenty-two historical receipts report successful runs on 24 distinct files under Lean 4.35.0. Each recorded source SHA-256 matches the transferred bytes. Two receipts cover different records in the same area-law file. Together the receipts give axiom lists for 401 distinct source-path/declaration pairs. Of 213 Lean citation occurrences in the stage DAG, 197 match a named declaration in those lists. The transfer checked files and receipts without invoking Lean.

| Declaration | Statement | Axioms reported by TFQM |
|---|---|---|
| [`involution_pair_cancels_sign`](../../../../atlas/ANA-320-FSP/lean4/FermionGinCore.lean) | For natural weight $w$ and integers $s_1,s_2$ with $s_1+s_2=0$, the weighted sum $ws_1+ws_2$ is zero. | `propext` |
| [`half_filled_bipartite_weight_nonneg`](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean) | In a linearly ordered field, positive determinant $p$ and the pairing equation $d_\downarrow=d_\uparrow/p$ imply $0\leq d_\uparrow d_\downarrow$. Establishing the pairing on a model is a separate step. | `Classical.choice`, `Quot.sound`, `propext` |
| [`two_distinct_exchange_roots`](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/LaughlinRootAmbiguity.lean) | For natural $m>1$, the distinct indices $1$ and $m+1$ are below $2m$ and both have monodromy value 2 in the supplied model. | `Quot.sound`, `propext` |

## Where coverage ends

Three declarations in files with matched receipts have no individual axiom list there. They are `linkOfAngle_gaugeAngle` in the Wilson-action file and the two `assembledWilsonDiracChemPotMatrix` results on gamma-five intertwining and determinant conjugation in the area-law file. All three declarations are present in the transferred source. [Wilson action](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean) · [Strong-coupling area law](../../../../lean4/FQCD/StrongCouplingAreaLaw.lean)

Nine citation occurrences refer to the top-level Meron character and switching-normal-form files, which have no matching individual axiom lists here. The top-level and archived Meron character modules have different hashes. The stage replay receipt covers the archived version. [Top-level Meron character](../../../../fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean) · [Archived Meron character](../../../../atlas/ANA-320-FSP/lean4/MeronCharacter.lean) · [Switching normal form](../../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SwitchingNormalForm.lean)

## The archived aggregate

The original PO-023 Lake package resolves the five ambiguous names. Its manifest uses the package directory as its source root, declares the aggregate and its 21 direct imports as roots, and lists no external packages. The component files import only core Lean and Std. The top-level TFQM aggregate at the inventory pin adds four other imports. [Package configuration](../../../../atlas/archive/papers/core/fsp/lean4/lakefile.lean) · [Dependency lock](../../../../atlas/archive/papers/core/fsp/lean4/lake-manifest.json)

The TFQM revision immediately before the paper consolidation, `93f5cd91c97a6b7b6b5602b0cf135bd47bd0f2a6`, contains the complete package. The aggregate and five components surviving at the inventory pin have identical blobs in that earlier package. The map gives the Git blob and SHA-256 for each of the 22 module files, the Lake configuration and lock, the toolchain pin and the historical axiom report. [Historical package](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/93f5cd91c97a6b7b6b5602b0cf135bd47bd0f2a6/papers/core/fsp/lean4)

TFQM’s October 21 report records a build of the 22 roots on Lean 4.35.0. It also prints individual axiom lists for the three cited integral normal-form laws. Soundness and completeness use `propext` and `Quot.sound`. Idempotence uses `propext`. Including these lists raises the citation coverage from 197 to 200 of 213. [Historical axiom report](../../../../atlas/archive/papers/core/fsp/lean4/axiom_report.txt)

The aggregate theorem `package_mechanization_total` states that `packageStatus` equals the string used in its definition. Its proof is `rfl`. The historical report supplies no individual axiom list for that declaration. The DAG’s master complexity dichotomy remains refuted. [Aggregate theorem](../../../../atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean) · [Pinned TFQM erratum](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign_change_log.md)
