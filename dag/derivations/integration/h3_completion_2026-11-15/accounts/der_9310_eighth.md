# DER-9310

id: DER-9310
full_recovery_honest: no

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
Lean: `fm/lean/WitnessedDifference/H3DischargeEighth.lean`, namespace `WitnessedDifference.H3DischargeEighth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_eighth.rs`.
Test: `code/rust/checks/checks_g10/tests/h3_discharge_eighth.rs`.

The module is a list-of-pairs home for the eighth `State`, `Step`, `Rename`, and `Compare` headlines. The named cost and reach stay outside this account.

## Clauses

- text: named cost and reach are OWE-42
  status: still-open
  note: `costA8_eq`, `reach8_iff_r`, `fewest_changes8_A`, and `fewest_changes8_B` are not stated here.
- text: State.lean has a concrete two-relation list state
  status: witnessed
  theorem: given_lists
  also: given_carrier_le_two
- text: Step.lean has one concrete step whose size moves by 1, and that step exists
  status: witnessed
  theorem: add_r_changes_size_by_one
  also: one_concrete_step, concrete_step_exists, add_term_step, add_term_changes_size_by_one, add_s_step, add_s_changes_size_by_one, remove_step, remove_changes_size_by_one, identify_step_on_given, identify_changes_size_by_one
- text: Rename.lean has one transposition that keeps size on one concrete state
  status: witnessed
  theorem: rename_preserves_size
  also: rename_swaps_given
- text: Compare.lean has one pair-count split
  status: witnessed
  theorem: compare_pair_split
  note: the split is not costA8 and not the owed reach.

## Recorded equality

Not a minimum over sequences.

Task: apply one exhibited change to the concrete two-relation list state `given`, and the other listed kinds on the states named in the theorems.
Comparison class: those exhibited steps, not every sequence of changes.
Cost measure: term-list length plus the two pair-list lengths.
On each exhibited step that measure moves by 1. The transposition keeps the measure on `given`.

The Rust file recomputes the shipped `h3_accounts` shape (`eighth_cost`, `eighth_lost`, `eighth_r_part`) on one two-term counted state. That check is the shape on that state. It is not the named cost.

## Close

The seed row is recovery=partial. costA8 on this carrier is the r-part cost plus the s-atom count. The two-name statement for every well-formed state stays OWE-42.
