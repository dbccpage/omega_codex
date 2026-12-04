# DER-9322

A refused identification leaves the given state, and its image stays out of the closure of non-refused steps.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentyfirst/paper.md`, `lean4/Twentyfirst/Refusal.lean`, and the seed functions `twentyfirst_identify`, `twentyfirst_add`, `twentyfirst_remove` in `code/rust/checks/checks_g10/src/h3_accounts.rs`.
`Refusal.lean` had no home in this repository. This module is that home on a standalone carrier. It does not import `Reach17`.

Lean: `fm/lean/WitnessedDifference/H3DischargeTwentyfirst.lean`, namespace `WitnessedDifference.H3DischargeTwentyfirst`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_twentyfirst.rs`, called as `checks_g10::h3_discharge_twentyfirst`.

Assumptions: a state is a term count, one assertion bit, and a legal bit. The given state is `(2, asserted, legal)`. The identification image is `(n - 1, not asserted, not legal)` at `n = 2`, which is `(1, false, false)`, matching `twentyfirst_identify`. Add increments `n` and keeps the other bits, matching `twentyfirst_add`. Remove clears the assertion bit and keeps the other bits, matching `twentyfirst_remove`. Refusal of that identification is the identity, as in the pin's `refusal_result`. A step may add, or remove when the assertion is present, or identify only when the image is legal. The image used here is never legal, so identification is not a step.

Intended result: refusal leaves the given state; add and remove each differ from it; the closure of non-refused steps from the given state does not contain the image. With term count at most 2, skipping refusals reaches 2 states, and the image is absent.

## Lower bound

Task: record whether the refused identification changes the given state, whether add and remove change it, and whether the image lies in the closure of non-refused steps.
Comparison class: add, remove, and identification-only-when-legal, from the given state. The Rust exploration is the same class with term count at most 2.
Cost measure: the number of performed changes. The refused identification is not performed, so it has no change count. No minimum is claimed over the pin's 12-round closure.

Witnessed: `refusal_leaves_given`, `identify_image_spec`, `add_changes_given`, `remove_changes_given`, `refusal_is_not_the_image`, `identify_given_refused`, `refusal_continues_by_a_term`, `refusal_continues_by_removal`, `add_in_closure`, `remove_in_closure`, `refusal_does_not_enter` (`¬ Reach given (identifyImage given)`). Supporting steps: `false_eq_true_elim`, `step_target_legal`, `reach_target_legal`. Each depends on no axiom. The local `Reach` is not `Reach17`. The Rust exploration at bound 2 reports reached count 2, the image absent, add and remove changed, and refusal unchanged.

Checks: Lean 4.33.0 exit 0. Standalone `rustc --edition 2021 --test` exit 0 (1 test).

Not claimed: the pin's refusing exploration at 3 terms and 12 rounds (109 results, 547 refusals) against the base closure. That run is a different comparison class.

full_recovery_honest: yes

Open clauses: none

Unresolved inside the comparison class: none.

## Close

The seed row is recovery=full. The refused image stays outside the discharge closure, and a separate carrier with a loop mark keeps its image outside its own closure.
