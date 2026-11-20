# Lean evidence for the TFQM fermion-sign stage

The 41 stage records cite 27 Lean source paths. Omega now carries 26 of them at their TFQM paths, together with the Wilson–Dirac module imported by the strong-coupling area-law file. Each transferred source and all 22 available contract companions have the same Git blobs as TFQM at `be848a5c3858ec1babe9201464bfc3cb66a2413a`. The map lists each source digest, import, DAG citation and matching receipt. [Source and receipt map](fermion_sign_lean_map.json) · [Paper and claim ledger](../../../../atlas/archive/fermion_sign_on_finite_graphs/README.md)

## What the receipts establish

Twenty-two historical receipts report successful runs on 24 distinct files under Lean 4.35.0. Each recorded source SHA-256 matches the transferred bytes. Two receipts cover different records in the same area-law file. Together the receipts give axiom lists for 401 distinct source-path/declaration pairs. Of 213 Lean citation occurrences in the stage DAG, 197 match a named declaration in those lists. The transfer checked files and receipts without invoking Lean.

| Declaration | Statement | Axioms reported by TFQM |
|---|---|---|
| [`involution_pair_cancels_sign`](../../../../atlas/archive/papers/core/fsp/lean4/FermionGinCore.lean) | For natural weight $w$ and integers $s_1,s_2$ with $s_1+s_2=0$, the weighted sum $ws_1+ws_2$ is zero. | `propext` |
| [`half_filled_bipartite_weight_nonneg`](../../../../lean4/FermionSignHubbardProtected.lean) | In a linearly ordered field, positive determinant $p$ and the pairing equation $d_\downarrow=d_\uparrow/p$ imply $0\leq d_\uparrow d_\downarrow$. Establishing the pairing on a model is a separate step. | `Classical.choice`, `Quot.sound`, `propext` |
| [`two_distinct_exchange_roots`](../../../../lean4/LaughlinRootAmbiguity.lean) | For natural $m>1$, the distinct indices $1$ and $m+1$ are below $2m$ and both have monodromy value 2 in the supplied model. | `Quot.sound`, `propext` |

## Where coverage ends

Three declarations in files with matched receipts have no individual axiom list there. They are `linkOfAngle_gaugeAngle` in the Wilson-action file and the two `assembledWilsonDiracChemPotMatrix` results on gamma-five intertwining and determinant conjugation in the area-law file. All three declarations are present in the transferred source. [Wilson action](../../../../lean4/FermionSignU1WilsonAction.lean) · [Strong-coupling area law](../../../../lean4/FQCD/StrongCouplingAreaLaw.lean)

Twelve further citation occurrences refer to three files transferred as source only. The top-level and archived `MeronCharacter.lean` have different hashes. The stage replay receipt covers the archived version. [Top-level Meron character](../../../../lean4/MeronCharacter.lean) · [Archived Meron character](../../../../atlas/archive/papers/core/fsp/lean4/MeronCharacter.lean) · [Switching normal form](../../../../lean4/SwitchingNormalForm.lean) · [Archived normal-form laws](../../../../atlas/archive/papers/core/fsp/lean4/NormalFormLaws.lean)

The final citation points to `FermionSignAll.package_mechanization_total`. Its archived module imports 21 names, five of which have both archived and top-level source candidates in TFQM. The map retains its source pin. Reproducing the aggregate requires resolving the intended imports and checking it in that environment. [Pinned aggregate](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/papers/core/fsp/lean4/FermionSignAll.lean)
