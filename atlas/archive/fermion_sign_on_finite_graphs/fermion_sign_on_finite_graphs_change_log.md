# Change log: The fermion sign on finite graphs

## 0.1.0, 2026-11-17

First draft, built from three archived folders (meron fixture, Hubbard sign boundaries, fermion-sign normal forms) and the 41 records of the fermion-sign stage.

- Added: proof-checker statements for summing pairs over a finite list (`involution_sum_zero`) and for the meron reduction summed over graphs (`meron_reduction`, `signed_sum_nonneg`), both in core Lean 4.35.0. Earlier records left both steps in prose.
- Added: a dependency-free exact Rust replay (26 checks) that recomputes every number of sections 3 to 5 from the model definitions, including the two negative determinant witnesses that the proof checker holds only as stored values.
- Added: the occupation-basis case of the three-leaf star with one fermion per spin (gauge exists), which shows that the tree obstruction needs two fermions of one spin.
- Rechecked: seven core-Lean files of the stage compile with no errors and no `sorry`.
- Not carried over: the language-model pilot of the meron folder (its passing runs had the answer in their prompts, so it measures nothing about discovery), the SQL implementation details, and the source manuscripts' wider claims that the stage records already withdraw.
- Changed no status in the derivation graph.
