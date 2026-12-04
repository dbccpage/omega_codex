# DER-9311

id: DER-9311
full_recovery_honest: no

The seed row is recovery=partial. The claims listed under Still open are pin claims this account does not carry. OWE-5008 records the open remainder.

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

Lean: `fm/lean/WitnessedDifference/H3DischargeNinth.lean`, namespace `WitnessedDifference.H3DischargeNinth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_ninth.rs`.
Test: `code/rust/checks/checks_g10/tests/h3_discharge_ninth.rs`, calling `checks_g10::h3_discharge_ninth::discharge_ninth`.

Sources: `paper/ninth/paper.md`, `paper/ninth/claim_ledger.md` (D4, D13), `lean4/Ninth/Compare.lean` (`eighth_cost_fails`), `lean4/Ninth/Rename.lean` (`size_rename9`). The shipped orbit census in `code/rust/checks/checks_g06/src/two_relation_counts.rs` stops at total 6.

## Gap clauses

1. Fewest changes equals size. Witness on one state: `one_term_fewest_is_size`. The empty state reaches the one-term state with an empty assertion list in one `addTerm`, the size is 1, and every walk in this class to that state has length at least 1.
2. `Compare.lean` had no live home. Refutation on that same state: `eighth_formula_fails_on_one_term`. The walk length is 1. The named eighth potential, size plus the `s` total plus twice `2 - min(loop, 1)` at loop 0, is 5. Those two numbers differ.
3. `Rename.lean` had no live home. Witness: `rename_preserves_size`. The cycle `0 ↦ 1 ↦ 2 ↦ 0` keeps the size of the state with terms `{0, 1, 2}`, one `r` pair `(0, 1)`, and one `s` loop at `2`. The size is 5.
4. Counts past the shipped total bound were unwitnessed. Witness: `past_total_bound` and `fixed_term_at_eight`. `twoTermCount 7 = 1716`, `twoTermCount 8 = 3235`, and `comb 15 7 / 2 = 3217`, which differs from the count at 8. The fixed term is added before the division.

The L1 four-tuple reversal is not this count. `series_through_five_not_the_other` evaluates the closed form through total 5 as `[1, 4, 20, 60, 170, 396]`. That list is not `[1, 4, 18, 44, 100, 180]`. The second list is the reversal series already recorded elsewhere through total 5. This file does not recompute it.

## Task, comparison class, and cost measure

Count, not a minimum.

Task: evaluate the two-term closed form at totals 7 and 8.
Comparison class: two-term orbits of total `t`, with the swap-fixed term present.
Cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.

Lower bound on the one-term state.

Task: reach the one-term state with an empty assertion list from the empty state.
Comparison class: the one change `Step.addTerm`.
Cost measure: the number of changes.
The minimum on this state is 1, and that number is the size.

## Checks

Lean 4.33.0 on the file, exit 0. Axiom print, then removed from the file.

No axioms: `past_total_bound`, `fixed_term_at_eight`, `series_through_five_not_the_other`, `Reach.zero_eq`, `one_term_reached`, `one_term_not_zero`, `one_term_fewest_is_size`, `eighth_formula_fails_on_one_term`, `rename_preserves_size`.

`discharge_ninth` calls `relation_orbit_counts(2, 8, 2)`, `two_term_count(7)`, and `two_term_count(8)`, and asks for 1716 and 3235. It does not call `two_term_orbits` and does not reimplement the walk. The crate module list was left unchanged, so this Rust check was not executed.

## Still open

Not carried: fewest changes for every well-formed state and every writing; commutation of a general renaming with each change; the eighth-reach lower bound of 2 from the eighth given; orbit counts for more than two terms past total 6.

Open clauses of the four gap sentences above: none.
