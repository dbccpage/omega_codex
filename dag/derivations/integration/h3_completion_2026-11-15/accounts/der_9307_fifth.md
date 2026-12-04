# DER-9307

id: DER-9307
omega: OWE-5004
full_recovery_honest: no

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
Lean: `fm/lean/WitnessedDifference/H3DischargeFifth.lean`, namespace `WitnessedDifference.H3DischargeFifth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_fifth.rs`.
Test: `code/rust/checks/checks_g10/tests/h3_discharge_fifth.rs`.

This discharge does not import a sixth-seed module. D19 is not decided here, and the unchosen multiplicity reading is not set equal to the sixth seed.

`cost` is `size + 2 * lost`. `size` counts terms and assertion copies. `lost` is `2` when `a = b`, else `1` when `(a, b)` is absent, else `0`. Term count alone does not give `cost cleared = cost given + 2`.

## Gap clauses

- text: `cleared_minimum` reaches the one-term state in two changes, equal to the cost gap
  status: witnessed
  theorem: cleared_minimum
  also: reach_cleared, not_in_one, cost_gap, cost_given, cost_cleared
  note: the registered witness is `WitnessedDifference.H3DischargeFifth.cleared_minimum`. `fm/lean/WitnessedDifference/H3SeedFifth.lean` is not a DAG node and not a Lake root.
- text: the rest of Fifth has no live home
  status: still-open
  note: D1–D18 are not all carried. Rows still open are listed below. D19 is left undecided.

## Derived rows D1–D18

- D1: witnessed on this carrier
  theorem: names_apart_if_arb
  also: names_apart_given
  note: a positive count of `(a, b)` together with a zero count of `(a, a)` forces `a ≠ b`.
- D2: partial
  witnessed: no_return_fails, removing_bra_is_a_step, cleared_minimum
  still-open: the classification that exactly two legal states on the given terms contain what is given; the three-change lower bound from the `bra` beginning to the one-term state.
- D3: still-open
  note: loop refusal, blocked identification of `(0, 1)` on `given`, and the legal remove and add-term steps are separate theorems. The attempt-count formula and the general obstruction iff are not theorems here.
- D4: witnessed
  theorem: add_loop_refused
  also: add_loop_refused_on_given
  note: adding `(x, x)` is refused on every state of this carrier.
- D5: still-open
  note: remove-then-identify on one copy is the cleared walk. Persistence through every other change, the general `M(u, v) + M(v, u)` length, and the two orders landing on one state are not theorems here.
- D6: still-open
  note: no theorem that every reached state is legal, well formed, and finite beyond the named states on the cleared walk.
- D7: partial
  witnessed: step_names_stay_merged, reach_names_stay_merged, merged_never_given
  still-open: that `(a, b)` stays absent after every sequence once the names are one term.
- D8: partial
  witnessed: cleared_minimum, size_can_fall
  witnessed on this carrier: `cleared_minimum`. `fm/lean/WitnessedDifference/H3SeedFifth.lean` is not a DAG node.
  still-open: the formula for every state; rise by at most one for every change; every writing; which changes raise the cost by one; every change moves the cost by an odd amount; the FREE closed form.
- D9: still-open
  note: no theorem that every legal state on this carrier is a result, and no comparison with the fourth seed's results.
- D10: still-open
  note: one removal answer is the cleared walk. "Exactly two builds" and "every answer is a sequence of performed changes" are not theorems here.
- D11: partial
  witnessed: rename_given, rename_preserves_cost
  still-open: commute for every change and every one-to-one rewriting, and equality of cost in every writing.
- D12: partial
  witnessed: no_return_fails, removing_bra_is_a_step
  note: `begunBra` reaches `given` by deleting `(1, 0)`, so containment is not necessary on this pair.
  still-open: the reachability iff, and the FREE clause.
- D13: partial
  witnessed: no_return_fails, cycle2_given, length_not_unique
  note: the fourth "no return" fails on this pair because removing `bra` is a step.
  still-open: mutual reachability on each class, comparability of any two results, and a two-change cycle on every state.
- D14: still-open
  note: no orbit certificate, no frontier count, no shortest-sequence exactness statement.
- D15: partial
  witnessed: passes_on_given, passes_on_fails_on_bra, begun_bra_both_directions
  note: on indices `0` and `1`, passing on holds for `given` and fails for `begunBra`, which has both directions and no loop.
  still-open: the same statement for every legal state.
- D16: partial
  witnessed: three_bra_minimum, routes_to_three_bra, three_bare_minimum, routes_to_three_bare, length_not_unique
  still-open: sequences of different lengths for every result, rather than for `given` and these two three-term states.
- D17: partial
  note: `fifth_two_term_round` encodes `1, 3, 5, 6` then `2r`. The Rust breadth-first count at `n <= 2` matches it for rounds `0` through `8`. The parts of `two_term_round_count` match the same function for `r = 0` through `12`. This is not a Lean theorem. The binomial count of shortest sequences is still-open. Rounds above 8 are not enumerated here.
- D18: partial
  witnessed: cycle2_given, no_return_fails
  note: `given` is distance 0 from itself and distance 1 from `begunBra`, so the two anchored zeros are not the same state. One two-change cycle is on `given`.
  still-open: a two-change cycle on every state, an odd cost step for every change, and the census counts of the two anchored runs.
- D19: not decided
  note: left open on purpose. This account does not say the unchosen multiplicity reading equals the sixth seed.

## Lower bound

Task: reach `cleared` (one term, both names on it, assertion list empty) from `given` (two terms, assertion `(0, 1)`, names `0` and `1`).
Comparison class: `ReachFrom given n cleared` by fifth changes on this carrier (add a term, add a non-loop assertion, remove one asserted pair, identify two present terms with neither directed pair asserted).
Cost measure: the number of changes `n`, set beside `cost cleared - cost given`.
Lower bound: `2`, attained by removing `(0, 1)` and then identifying `0` with `1`.

Separate bounds of the same shape, also `2`, are `three_bra_minimum` and `three_bare_minimum`.

## Axioms

No declared axiom. `cleared_minimum` and `not_in_one` depend on `propext` and `Quot.sound`. `identify_given_blocked`, `not_three_bra_one`, `three_bra_minimum`, `not_three_bare_one`, and `three_bare_minimum` depend on `propext`. The other theorems in the module depend on no axioms.

## Checks

`lean` on `fm/lean/WitnessedDifference/H3DischargeFifth.lean` exited 0.
`rustc --edition 2021 --test` on `code/rust/checks/checks_g10/src/h3_discharge_fifth.rs` exited 0, and the resulting test binary exited 0 (walk length 2; enumeration matches the series on rounds `0` through `8`).
`lib.rs` was not edited. `cargo` was not run.

## Close

The seed row is recovery=partial. On one bra-given identification the two readings assign different costs, and they agree when the second multiplicity is absent. Row D19 is not assigned to another seed.
