# DER-9305

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Lean: `fm/lean/Math/WitnessedDifference/H3DischargeThird.lean`, namespace `WitnessedDifference.H3DischargeThird`.
Rust: `code/rust/checks/checks_g10/src/h3_discharge_third.rs` (`discharge_third`), test `code/rust/checks/checks_g10/tests/h3_discharge_third.rs`.

Carrier: `List Nat` for marks, left cons as the step. No `Equiv.Perm`. The up-to-writing clause witnessed here is that carrier, not a rewriting of an arbitrary state.

Lower bound. Task: tell whether a later list of marks is a left-append reach of an earlier list. Comparison class: pairs of lists of marks. Cost measure: the number of left-cons steps, equal to the length gap.

## Clauses

### Up-to-writing

- witness: `up_to_writing`, `up_to_writing_reach`, `later_only_when_inside`
- status: witnessed
- source paths: `paper/third/claim_ledger.md` D12; `lean4/Third/Rename.lean` (`reach2_iff_some_writing`, not restated); `fm/lean/Math/WitnessedDifference/H3DischargeThird.lean`

The witnessed reading is left append of the list itself. A general embedding that rewrites names is not in this file.

### Containment, one-way

- witness: `suffix_antisymm`, `contain_of_reach`, `contain_marks`
- status: witnessed
- source paths: `paper/third/claim_ledger.md` D5; `lean4/Third/Contain.lean` (`Contains.antisymm`, `Step2.contains`, `Reach2.contains`)

D5 on this carrier: a left extension contains the earlier list, mutual suffixes are equal, and the concrete lists `[0, 1]` and `[2, 0, 1]` contain only forward. `Contains.carries` is not restated. Assertion-set containment on `St` is not restated.

### Unique length

- witness: `length_unique`, `reach_length`, `step_length`
- status: witnessed
- source paths: `paper/third/claim_ledger.md` D8; `lean4/Third/Cost.lean` (`Reach2.length_unique`, `Reach2.size_eq`)

Two left-append reaches between the same lists have one step count, the length gap. `fewest_changes2_A`, `fewest_changes2_B`, and `reach2_by_additions` are not restated.

### No return

- witness: `no_return`, `reach_antisymm`, `reach_eq_of_zero`
- status: witnessed
- source paths: `paper/third/claim_ledger.md` D13; `lean4/Third/Cost.lean` (`Reach2.no_return`, `Reach2.antisymm`)

A positive left-append reach has no return reach. `Reach2.split_mono` and `reach2_antisymm_writing` are not restated.

### `lean4/Third/Answers.lean`

- witness: `answers_obstructed_mask`
- status: witnessed for paper D3 on one legal mask (start bit `2`; diagonals `1` and `8` obstruct; off-diagonal `4` does not). The file as a whole is still-open.
- source paths: `paper/third/claim_ledger.md` D3; `lean4/Third/Answers.lean` (`Try2.obstructed_iff`)

Not restated, and not proof lemmas of that one mask: `Step2.toTry2`, `Try2.step2_or_xrx`, `Try2.legal_iff`, `addTerm_unobstructed`, `build_answer2`, `build_answer2_reverse`, `no_change_asserts_xrx`, `xrx_outcome_unreachable`, `two_sequences`.

### `lean4/Third/Contain.lean`

- witness: `suffix_antisymm` for D5's one-way clause on suffixes, plus `contain_marks`
- status: witnessed for that D5 clause on `List Nat`. The file as a whole is still-open.
- source paths: `paper/third/claim_ledger.md` D5; `lean4/Third/Contain.lean`

Not restated, and not proof lemmas of `suffix_antisymm`: `Contains.refl`, `Contains.trans`, `Contains.carries`, `Reach2.term_persists`, `Reach2.asserted_persists`, `Reach2.name_a`, `Reach2.name_b`, `Reach2.arb_persists`, `Reach2.bra_persists`, `Reach2.names_apart`, `Reach2.two_terms`, `Reach2.card_T_le`, `Reach2.card_A_le`, `Reach2.obstruction_persists`, `Reach2.xrx_still_obstructed`, `Reach2.split_mono`.

### `lean4/Third/Step.lean`

- witness: `step_two_kinds`
- status: witnessed for the two-kind step on writing `g0` (terms `[0, 1]`, assertion `(0, 1)`), including that the outcomes differ from a one-term drop and from a merged diagonal. The file as a whole is still-open.
- source paths: `paper/third/claim_ledger.md` D7 (`Step2.ne_remove`, `Step2.ne_identify`); `lean4/Third/Step.lean`

Not restated, and not proof lemmas of `step_two_kinds`: `Step2.toStep3`, `Step2.toStep`, `Step3.identify_or_step2`, `Reach2.toReach3`, `Reach2.trans`, `Reach2.legal`, `Reach2.wf`, `Reach2.nonempty`, `Reach2.size_le_inherited`, `Reach2.costA_le_inherited`, `Reach2.costB_le_inherited`.

## Recovery

`full_recovery_honest`: no

Still open: the declarations listed under Answers, Contain, and Step that are not the witnessed headlines; `Equiv.Perm` up-to-writing (`reach2_iff_some_writing`); D8's fewest-change equations on `givenA` / `givenB`; D13's split monotonicity and rewriting form.

## Close

The seed row is recovery=partial. One name swap preserves length, and one added term raises the term-plus-assert count by 1.
