# DER-9324

Finite home for the twenty-third gap on one triple. The cost is `n` plus the least shift sum on that triple. Equality with Phi_1 is not stated. That clause stays open as OWE-37.

Lean module: `fm/lean/WitnessedDifference/H3DischargeTwentythird.lean`, namespace `WitnessedDifference.H3DischargeTwentythird`.
Rust checks: `code/rust/checks/checks_g10/src/h3_discharge_twentythird.rs` and `code/rust/checks/checks_g10/tests/h3_discharge_twentythird.rs`.
Library path for the check: `checks_g10::h3_discharge_twentythird`.

Source pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Read, and not edited:

- `lean4_core/Twentythird/Map.lean`. The file names `arbTwice`, `arbBra`, `ReadBack3`, and the pair separations. Those declarations are not given a home here.
- `lean4_core/Twentythird/Cost.lean`. `shiftSum` is the sum of `|e(x, y) + g x - g y|`. `cost3_iff_min` states the fewest changes as `n` plus the least such sum. This home uses that formula on one triple.

The existing twenty-third example is the same triple. Atoms `r(0, 1)` and `s(1, 2)` give excesses `1` and `-1`. Gauge 0 has shift sum 2. The box `g(1), g(2)` in `-3..=3` has least 2. The cost at `n = 3` is 5. The triple total has absolute value 0, which is not that shift sum.

## Lower bound

Task: the least shift sum on the triple `(1, -1, 0)` placed at `(0, 1)`, `(1, 2)`, and `(2, 0)`.

Comparison class: each integer pair `(g1, g2)`, with the gauge at 0 fixed at 0. The Rust check repeats the existing box, `g(1)` and `g(2)` each in `-3..=3`.

Cost measure: `n` plus the sum of absolute shifted excesses, with `n = 3`.

Bound: the shift sum is at least 2 for each integer pair in the Lean statement, gauge 0 attains 2, and the cost is 5.

## Theorems

- `triple_edges`
- `shiftSum_ge_two`
- `shift_at_zero_is_least`
- `cost_on_example`
- `shift_sum_differs_from_triple_total`
- `cost_not_identified_with_owed_translation`

`cost_not_identified_with_owed_translation` states that the example cost is 5 and that the owed translation is not stated in the module. The Lean text does not name Phi_1 and does not state equality with it.

full_recovery_honest: no

## Open

OWE-37 stays open. Phi_1 is the owed carrier translation between the least shift sum and the cochain carrier. This account does not state that equality.

`Map.lean` still has no declaration-level home. `ReadBack3`, `seventh_pair_apart`, `seventh_pair_merge`, `twentysecond_pair_apart`, `ninth_pair_apart`, `first_pair_states`, `first_pair_apart`, `first_pair_merge`, and `carried_additions_merge3` are not carried here.

## Close

The seed row is recovery=partial. On this example the cost is n plus the least shift sum, and a term count reaches another exactly when the other count is positive or both are zero. Equality with Phi_1 stays OWE-37.
