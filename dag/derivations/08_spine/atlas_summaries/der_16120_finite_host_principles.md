# DER-16120: Rust census of finite host principles

The Lean module `WitnessedDifference.FiniteHostPrinciples` states ten results and no others. The Lean file is unchanged.

`finite_selection` says that a total relation on `Fin n`, into any codomain, has a section. The proof inducts on `n` and does not decide the relation or require a unique value.

`finite_comprehension_iff_em` says that a Boolean characteristic function for every predicate on every `Fin n` exists if and only if excluded middle holds for every proposition. The Rust census does not show that equivalence. Every bit it reads is already decided.

`access_refl`, `access_trans`, and `atom_monotone` are the access and atom laws of the three-world fork. `fork_root_em_fails` and `fork_root_wlem_fails` say that the root has neither the atom nor its negation, and neither that negation nor the double negation. `fork_no_characteristic_bool` says no Boolean chosen at the root persists on both leaves.

`diagonal_untracked` says that no tracked Boolean function graphs the diagonal of `returnsTrue`. `diagonal_total_unique` says that excluded middle makes that diagonal total and single-valued at each input. The census does not take that premise and does not range over every program.

The Rust census is `code/rust/math/information_theory/succession/finite_host_principles.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: decide whether a total relation on `Fin n` has a section. Comparison class: every subset of `Fin n × Fin n`, for `n` from `0` through `4`. Cost: the number of domain indices read while building one least-index section. There are `2^{n^2}` relations and `(2^n - 1)^n` total ones: `1`, `1`, `9`, `343`, and `50625`. Each total relation gets the least related value at each index. A row with no value does not get a section. `n = 5` is not scanned, and neither is an arbitrary codomain. The Lean statement for every `n` and every codomain stays with Lean.
- Task: decide access, atom monotonicity, excluded middle at the root, weak excluded middle at the root, and whether one Boolean reading of the atom persists. Comparison class: `root`, `left`, and `right`, all nine access pairs, and both Boolean values. Cost: three worlds. Access holds when the source is the root or the two worlds are equal. The atom holds only at `left`. It stays at `left` and does not move to `root` or `right`. Negation of the atom fails at the root and at the left leaf, and holds at the right leaf, so both excluded middle and weak excluded middle fail at the root. `true` disagrees with the atom at `right`. `false` disagrees at `left`.
- Task: decide whether a row is a tracked Boolean graph of the diagonal. Comparison class: program and input indices `0` through `7`, and all `256` assignments of those diagonal cells. Cost: one diagonal cell per program index. The graph bit at `n` is the opposite of the cell `T(n,n)`. Row `e` carries that cell at input `e`, so it is not the graph. Off-diagonal cells are not scanned. Index `8` is not a row of the table. The Lean diagonal theorem for every program stays with Lean.

The intended choice-free Lean 4 calculus still needs a sound interpretation in the relevant separating models. OWE-200 remains open. The dossier is `dag/derivations/08_spine/der_16120_finite_host_principles.md`. The Lean receipt is `dag/derivations/08_spine/evidence/lean_receipts/der_16120.json`.
