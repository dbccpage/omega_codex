# DER-9321

Order-invariance of three additions on a finite carrier, with `addedCount` kept apart from the round.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentieth/paper.md`, `lean4/Twentieth/Order.lean`, `code/twentieth/order.py`.
`fm/lean/WitnessedDifference/H3AccountTwentieth.lean` is not a DAG node and not a Lake root. This node does not use it as a witness. The registered readings are `added_cleared` (`addedCount` is `-1`) and `added_oneTerm` (`addedCount` is `-2`) in `WitnessedDifference.H3DischargeTwentieth`, together with the order census `order_invariance` and `added_count_both_orders`.

Lean: `fm/lean/WitnessedDifference/H3DischargeTwentieth.lean`, namespace `WitnessedDifference.H3DischargeTwentieth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_twentieth.rs`, called as `checks_g10::h3_discharge_twentieth`.

Assumptions: a state is four term bits and two assertion bits. The given state has terms 0 and 1 and assertion `0 r 1`. `addedCount` is `(term count + assertion count) - (2 + 1)`, the same difference as `h3_accounts::added_count`. The three additions are add-term 2, add-term 3, and add assertion `1 r 0`. That assertion mentions only terms already present, so either order is an addition sequence. Removal clears `0 r 1`. Identification drops term 1 and both assertions between 0 and 1.

Intended result: both orders end at the state with all four terms and both assertions, and that state has `addedCount` 3. Removing `0 r 1` is one move and adds `-1`. The one-term state after the next identification is two moves and adds `-2`.

## Lower bound

Task: record whether two orders of the same three additions reach one state and one `addedCount`, and compare `addedCount` with the round on the removal-then-identification path.
Comparison class: the two orders of add-term 2, add-term 3, and add assertion `1 r 0`, and the path remove `0 r 1` then identify, from the given state. The Rust census widens the addition class to all six orders of those three moves.
Cost measure: the round, counted as the number of moves. `addedCount` is a second measure. No minimum is claimed over a larger class.

Witnessed: `added_cleared` (`addedCount cleared = -1`), `added_oneTerm` (`addedCount oneTerm = -2`), `additions_diverge` (the inequality, the two runs, rounds 1 and 2), `order_invariance` (both orders equal `addedEnd`, and the two `addedCount` values are equal, and that value is 3), `added_count_both_orders`. Each depends on no axiom. The Rust breadth-first census of the six orders returns one end state and added count 3. The explicit double path meets on that same state.

Checks: Lean 4.33.0 exit 0. Standalone `rustc --edition 2021 --test` exit 0 (3 tests).

Not claimed: the pin's two listings inside 3 terms and 12 rounds (109 results, empty `layer_mismatch`). That run is a different comparison class.

full_recovery_honest: yes

Open clauses: none

Unresolved inside the comparison class: none.
