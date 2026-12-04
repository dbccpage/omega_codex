# DER-9312

id: DER-9312
full_recovery_honest: no

The seed row is recovery=partial. The claims listed under Still open are pin claims this account does not carry. OWE-5009 records the open remainder.

Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

Lean: `fm/lean/WitnessedDifference/H3DischargeTenth.lean`, namespace `WitnessedDifference.H3DischargeTenth`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_tenth.rs`.
Test: `code/rust/checks/checks_g10/tests/h3_discharge_tenth.rs`, calling `checks_g10::h3_discharge_tenth::discharge_tenth`.

Sources: `paper/tenth/paper.md` (D12), `paper/tenth/claim_ledger.md` (C-L2), `lean4/Tenth/Compare.lean` (`tagged_one_nothing`, `tagged_cost_fails`, `tagged_extra`), `lean4/Tenth/Rename.lean` (`leftover_swap_addTerm`, `leftover_swap_remove`).

## Gap clauses

1. One-step bare criterion. Witness: `one_step_bare`. The empty pair leaves both terms bare, so the identification tag is clearable, and `Step.identify` reaches the one-term clearable state in one change from the two-term nothing state. `cross_not_bare` records the opposite on the pair `(0, 1)`: neither term is bare, and the tag is uncleared.
2. C-L2 was unstated. The ledger row says: "Unchosen, kept: leftover tags the result." The paper says: "A result is a ninth state together with the leftover of the incoming change; the beginning is tagged nothing left." `c_l2_tags_the_result` states that reading on this carrier: the beginning is empty and tagged nothing, and the one-term shape carries both tags. C-L2 is that reading, not a numeric identity. Under it, D12 says the clearable tag costs 3 against size 1. `clearable_costs_three_against_size` states that comparison. `clearable_minimum` states the lower bound 3.
3. `Rename.lean` had no live home. Witness: `relation_swap_one_state`. Exchanging the two relations on the one-term `r` loop keeps the size. Adding a term raises that size by one on the state and on the exchange. Dropping the loop reaches the same underlying state from both. An addition is recorded as nothing. Dropping the loop is recorded as clearable.

## Task, comparison class, and cost measure

Lower bound.

Task: reach the one-term state tagged clearable from the empty state tagged nothing.
Comparison class: `Reach start oneClear k` for the five tagged changes `add0`, `add1`, `link`, `unlink`, and `identify`.
Cost measure: the number of changes `k`.
The minimum is 3. The nothing tag on the same one-term state is a different result and is reached in 1. The size 1 is not this cost.

The one-step bare comparison is one identification of the two-term state with no assertion. Its cost is 1. The cross pair is not that step.

## Checks

Lean 4.33.0 on the file, exit 0. Axiom print, then removed from the file.

No axioms: `Reach.zero_eq`, `tagged_one_nothing`, `tagged_clearable_route`, `tagged_extra`, `c_l2_tags_the_result`, `clearable_costs_three_against_size`, `one_step_bare`, `cross_not_bare`, `swapRel_invol`, `relation_swap_one_state`.

`propext` only: `clearable_not_sooner`, `clearable_minimum`.

`discharge_tenth` calls `tagged_distance`. From the empty start it asks for `Some(1)` to the one-term nothing tag and `Some(3)` to the one-term clearable tag, and `None` at bound 2. From the two-term state with no atoms it asks for `Some(1)` to the clearable state. `cross_assertion_identify` is asked to be uncleared, term count 1, and distinct from the clearable state. The crate module list was left unchanged, so this Rust check was not executed.

## Still open

The identification case of relation exchange is unclosed in `lean4/Tenth/Rename.lean`. It stays unclosed here.

Not carried: totality of the three-outcome classification as a function; the 2-term 4-round census; the bare criterion for every state rather than the empty pair and the one cross pair.

Open clauses of the three gap sentences above: none.
