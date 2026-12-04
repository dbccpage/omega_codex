# DER-9316

Two-relation census home for the fourteenth seed. The length-3 removal of size 1 is restated on a separate carrier.

DER-9301 already records the finite minima on the fourteenth, fifteenth, and nineteenth carriers, including a three-step tagged minimum of size 1. This node does not repeat that minimum as a new finite-minimum claim.

Gap clauses:

- The registered witness is `remove_length_three_size_one` in `fm/lean/WitnessedDifference/H3DischargeFourteenth.lean`. It reaches the one-term leftover in three changes, and the size is 1. The route is add-term, add-loop, remove-loop. `leftover.size = 1`. No shorter sequence of the four acts ends at the leftover. Supporting statements: `route_three`, `size_one`, `not_in_zero`, `not_in_one`, `not_in_two`. `fm/lean/WitnessedDifference/H3AccountFourteenth.lean` is not a DAG node and not a Lake root.
- The two-relation census had no live home. Census witness: `crate::h3_close_fourteen::fourteenth_tagged_census_bound2_rounds5`, called from `discharge_fourteenth` in `code/rust/checks/checks_g10/src/h3_discharge_fourteenth.rs`. The test call is `code/rust/checks/checks_g10/tests/h3_discharge_fourteenth.rs`.

Counts checked inside that function: 131 tagged results, 101 ninth results, 30 costs other than the size, nothing-tag count 101 with cost equal to the size, one-term size 1, nothing-tag cost 1, pair-tag cost 3, merge-tag cost 3. Removals in `r` and in `s` write the same pair. The first change from empty adds a term and leaves nothing.

Task: reach the one-term leftover from the empty tagged state.
Comparison class: finite sequences of add-term, add-loop, remove-loop, and identify.
Cost measure: the number of changes. The exhibited sequence has length 3. The size of the leftover is 1.

Assumptions: the Lean carrier is those four acts, not the census walk. The census walk is the Rust function named above. This slice does not record a fresh run of that walk. The crate root was left unchanged.

Intended result: a length-3 route of size 1 on the Lean carrier, and a call to the existing two-relation census.

Checks: `lean` on `H3DischargeFourteenth.lean` exited 0. The fourteenth Rust file was not compiled here, because it calls `crate::`.

Theorems: `route_three`, `size_one`, `not_in_zero`, `not_in_one`, `not_in_two`, `remove_length_three_size_one`.
Axioms: none.

Unresolved questions: none for these two clauses.

full_recovery_honest: yes

Open clauses: none

Source pin: https://github.com/dbccpage/H3V7N5QF commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
