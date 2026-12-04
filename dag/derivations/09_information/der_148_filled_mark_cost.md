---
id: "DER-148"
code: "H3V-FILLED-MARK-COST"
title: "Filled Marks: Additive Seed-23 Cost Plus Fills, Parity Failure, Told Classification and Identify-Dependent Reachability (Seeds 24 and 25)"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.FilledMarkCost"
lean_file: "fm/lean/WitnessedDifference/FilledMarkCost.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_filled_mark_cost_verification.json"
parents:
  - "DER-97"
  - "DER-64"
  - "DER-37"
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
children:
  - "OWE-37"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_filled_mark_cost_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-148: Filled Marks: Additive Seed-23 Cost Plus Fills, Parity Failure, Told Classification and Identify-Dependent Reachability (Seeds 24 and 25)

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification. The module prices reaching a result from the empty state under a declared class of changes and states which results can reach which. Its lower bounds range over that class only. It is not a structural obstruction outside the class, not a performed witnessing, and it carries no physical reading.

**The model.** DER-97 supplies the state `St` (`n` terms, a list of atoms), its four changes, the excess table, the seed-23 sameness `Same3` and the seed-23 cost `Cost3`. This module adds filled marks and a fifth change, filling.

- Seed 24: `FSt` is a state with `fl : Nat → Bool` saying which terms are filled. Filling a term marks it and asserts nothing.
- Seed 25: `TSt` is a state with a list `T` of filled triples, each written from its least term.
- Reading C-I1 for identification: the merged term is filled if either term was (seed 24); each filled triple is mapped, triples left without three different terms are dropped and duplicates are kept once (seed 25).

A result is the class of a state under `FSame` (seed-23 sameness of the assertions and the same filled present terms) or `TSame` (seed-23 sameness and the same filled triples up to rearrangement). `Told P`: some filled term has a loop of nonzero excess.

**What is derived.**

1. Telling. A result is told apart from the result with the same filled terms and nothing asserted exactly when some filled term has a loop of nonzero excess. A told result is not the result asserting nothing. Told is a property of the result. If every loop has excess zero, no choice of filled terms tells. A result that neither asserts nothing nor is told is of one of three kinds: a nonzero loop only at an unfilled term (one filling then tells); every loop zero with a nonzero two-way sum; every loop and two-way sum zero with a nonzero sum around three terms. In the last two no filling tells.
2. **The minima.** Task: starting from the empty state, reach some state of the result of `P`. Comparison class: every finite run of the five changes (add a term, add an assertion between present terms, remove an asserted atom, identify two different present terms with marks carried by C-I1, fill). Cost measure: the number of changes. Value: the seed-23 cost of the assertions plus the number of filled terms (seed 24), or plus the number of filled triples (seed 25). A filling raises the value by one.
3. Parity fails. In seed 23 every change moves the cost by an odd amount. With filled marks, identifying two filled terms moves the cost from 4 to 2, and identifying two terms of a filled triple moves it from 4 to 2.
4. Reachability, seed 24. Under C-I1 a filled term never goes away. A result reaches another exactly when (the other has a term or the first is empty) and (the other has a filled term or the first has none). The seed-23 criterion fails exactly from a result with a filled term to one without.
5. Reachability, seed 25. A result reaches another exactly when the other has a term or the first is empty: filled triples can vanish by identification. The empty result is never returned to.

## §2. Derivation

Step 1 (telling). `told_iff`: there is `x < n` at which `WdpBatch4.TermBalances24` of the excess table differs between `P` and `nothingOf P`, iff `Told P`. `told_not_nothing`: `Told P → ¬ Same3 P.st ⟨P.st.n, []⟩`. `told_congr`: `FSame P Q → (Told P ↔ Told Q)`. `never_told_of_loops_zero`: if `excess G x x = 0` for all `x < G.n`, then `¬ Told ⟨G, F⟩` for every `F`. `told_after_fill`: if `x < n` and `excess P.st x x ≠ 0` then `Told (P.fill x)`. `not_told_cases`: from `¬ Same3 P.st ⟨P.st.n, []⟩` and `¬ Told P`, `ThreeKinds P`. Witnesses that each kind is inhabited: `awayOne_fixture`, `twoWayFilled_never_told`, `aroundFilled_never_told`; `toldOne_told` and `identify_tells` (an identification can turn a result that is not told into a told one). `not_told_cases_needs_hyps`: both hypotheses are used.

Step 2 (seed-24 cost). `fcost_eq` (hypothesis `P.st.WF`, the assertions half of well-formedness): `Cost3 P.st c → FCost P (c + P.fc)`, where `P.fc` is the number of filled present terms. `fcost_eq_of_wf` is the form with all of `FSt.WF`, used inside. `fcost_exists`: every such `P` has a cost. `fcost_bare`: with no filled term the cost is the seed-23 cost. `fill_cost`: for an unfilled `x < n`, `FCost P (c + P.fc) ∧ FCost (P.fill x) (c + P.fc + 1)`. The lower bound for every run is `FReach.pot_le` and attainment is `reach_upper`.

Step 3 (seed-25 cost). `tcost_eq` (`P.WF`): `Cost3 P.st c → TCost P (c + P.T.length)`. `tcost_bare`. `tfill_cost`: for a triple within the terms, distinct, written from its least term and not yet filled, the cost rises by one. Lower bound `TReach.psi_le`, attainment `reach_build`.

Step 4 (parity). `identify_two_filled_even`: `FStep pairFilled pairIdentified ∧ FCost pairFilled 4 ∧ FCost pairIdentified 2`. `parity_fails`: `TStep triFilled ⟨⟨2, []⟩, []⟩ ∧ TCost triFilled 4 ∧ TCost ⟨⟨2, []⟩, []⟩ 2`.

Step 5 (reachability, seed 24). `filled_persists`: `FReach P Q k → P.HasFilled → Q.HasFilled`. `filled_reach_iff` (both well formed): `FReachR P Q ↔ (0 < Q.st.n ∨ P.st.n = 0) ∧ (Q.HasFilled ∨ ¬ P.HasFilled)`. `seed23_criterion_fails_iff`: `(ReachR P.st Q.st ∧ ¬ FReachR P Q) ↔ (0 < Q.st.n ∨ P.st.n = 0) ∧ P.HasFilled ∧ ¬ Q.HasFilled`. `oneFilled_not_reach` is the instance. `i2_unfills`: under the alternative reading C-I2 (merged term filled only if both were) the filled set would be empty after one identification where C-I1 keeps it.

Step 6 (reachability, seed 25). `triple_reach_iff` (both well formed): `TReachR P Q ↔ 0 < Q.st.n ∨ P.st.n = 0`. `empty_never_returned_t`. `triple_vanishes`: `TReachR triFilled (tbare ⟨3, []⟩)`.

Step 7 (negative fixtures on hypotheses). `fill_needs_unfilled`: filling a filled term does not raise the cost. `tfill_needs_new_triple`: a repeated triple has no cost at all. `triple_clauses_needed`: the within, distinct and least clauses of `TSt.WF` are each read by `tcost_eq`. `badStart_fixture`: the marks half of `FSt.WF` of the start is read by `filled_reach_iff`.

## §3. Lean Correspondence

Module `WitnessedDifference.FilledMarkCost` in `fm/lean/WitnessedDifference/FilledMarkCost.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_filled_mark_cost_verification.json`: the receipt records 103 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally Quot.sound, propext: 71; none: 15; propext: 17. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 103 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `told_iff`
- `told_not_nothing`
- `told_congr`
- `never_told_of_loops_zero`
- `told_after_fill`
- `not_told_cases`
- `toldOne_told`
- `awayOne_fixture`
- `twoWayFilled_never_told`
- `aroundFilled_never_told`
- `identify_tells`
- `fcost_eq`
- `fcost_exists`
- `fcost_bare`
- `fcost_eq_of_wf`
- `fill_cost`
- `tcost_eq`
- `tcost_bare`
- `tfill_cost`
- `identify_two_filled_even`
- `parity_fails`
- `filled_persists`
- `filled_reach_iff`
- `seed23_criterion_fails_iff`
- `oneFilled_not_reach`
- `i2_unfills`
- `triple_reach_iff`
- `empty_never_returned_t`
- `triple_vanishes`
- `badStart_fixture`
- `triple_clauses_needed`
- `not_told_cases_needs_hyps`
- `fill_needs_unfilled`
- `tfill_needs_new_triple`

Supporting statements bound to the node: `idF_iff`, `idF_of`, `idF_false`, `FReach.trans`, `FReach.single`, `FStep.wf`, `FReach.wf`, `bare_wf`, `FSt.F_out`, `FStep.of_step`, `FReach.of_reach`, `FReach.forget`, `FStep.hasFilled`, `fcount_congr`, `fcount_zero`, `fcount_fill`, `fc_fill`, `fc_addTerm`, `ite_le_ite`, `fcount_image_le`, `fc_identify_le`, `FSame.fc`, `FSame.hasFilled`, `FStep.pot_le`, `FReach.pot_le`, `gain_none`, `reach_fill_to`, `reach_upper`, `FCost.unique`, `cost3_nothing`, `pairFilled_wf`, `reach_clear_f`, `reach_grow_f`, `reach_atoms_f`, `collapse_f`, `glue_move`, `idF_move`, `fill_same`, `reach_from_one`, `bad_start_inv`, `Tri.norm_least`, `Tri.norm_within`, `Tri.norm_distinct`, `mem_dedup`, `dedup_nodup`, `length_dedup_le`, `length_carry_le`, `mem_carry`, `TReach.trans`, `TReach.single`, `carry_wf`, `TStep.wf`, `TReach.wf`, `tbare_wf`, `TStep.of_step`, `TReach.of_reach`, `TReach.forget`, `nothing_filled_of_lt_three`, `TStep.psi_le`, `TReach.psi_le`, `reach_fill_all`, `reach_build`, `build_same`, `triFilled_wf`, `not_tcost_of_bad_triple`, `reach_clear_t`, `reach_grow_t`, `reach_atoms_t`, `collapse_t`.

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01), `S5_additive_cost_target` (OWE-03), `M3_step_history_dynamics` (OWE-04).

Edges:

- from `DER-97` (derives): Imports GaugeCostDistance: St, Step, Reach, excess, phi, Same3, Cost3, cost3_iff, cost3_exists, same3_nothing_iff_obstructionFree, Same3.loop, Same3.twoWay, Same3.around.
- from `DER-64` (extends_to): Sits beside MarkedGaugeTransport (whose SameFixed bridges Same3, reached through GaugeCostDistance) without importing it; adds filled marks, their additive cost and reachability.
- from `DER-37` (extends_to): Sits beside Source25PairTransport without importing it; its carry drops degenerate triples as reading C-I1 does here; adds cost, parity failure and reachability for filled triples on the PairExcessCost carrier.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-03` (requires_admission): The module states an exact minimum of a change count, seed-23 cost plus the number of filled marks, as an additive cost target.
- from `OWE-04` (requires_admission): The module works over step histories (runs of the five changes) and reachability between results.
- to `OWE-37` (motivates_bridge; OWED): The filled-mark cost builds on the shift sum and states no relation to Phi_1.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, `lean4_core/Twentyfourth/{Basic,Same,Tell,Cost,Reach}.lean` and `lean4_core/Twentyfifth/{Fill,Cost,Reach}.lean`. The header states the source files were read to learn what is claimed and that the definitions and derivations are written on the carrier of `WitnessedDifference.GaugeCostDistance` (DER-97), not copied.

Differences from the source, as recorded: `told_iff` goes through `WdpBatch4.TermBalances24` of the excess table, not the source's count on atoms; sameness is read on the present terms; the criterion failure is an iff where the source has one instance; the C-I2 witness is the filled set only, with no C-I2 change relation; seed-25 `fill` is given a triple already written from its least term, where the source normalises at filling; terms are named as given and renaming is not carried.

Named modelling inputs without a catalogue key (not Lean axioms): the chosen carrier (`St` with a `Bool` predicate or a list of triples); readings C-inh, C-F1, C-O1 and C-I1; the loop excess as the chosen readout for "told"; `DecidableEq`.

The edges from DER-64 and DER-37 record neighbouring modules that are not imported.

## §6. Limits and What Is Not Claimed

- Every lower bound is over runs of the five declared changes at unit cost, from the empty state.
- The value is stated in terms of `Cost3` of DER-97. Nothing here states or assumes how `Cost3` relates to a minimum over potentials on edge cochains; that carrier translation to `Phi_1` stays OWED (OWE-37).
- `filled_persists` and `filled_reach_iff` depend on reading C-I1. `i2_unfills` shows the filled set under C-I2 would differ. Reading C-I3 is not carried.
- Two states that differ by swapping term names are not `FSame` here, and no theorem relates their costs.
- Fixture gaps recorded in the header: whether the marks half of the target's well-formedness is read by `filled_reach_iff` is not fixtured; no fixture is given for the triples half of the target of `triple_reach_iff`.
- Not carried, as recorded: `shortest24`, `Step24.cost_le`, `Step25.cost_le`, the source's no-return statements, `Cost24.congr`, rewriting of terms, the exchange of relations, and the seed-25 `Balance`, `Blind`, `Map`, `Record` files.

## §7. Discrepancies between the DAG Text and the Lean

One wording point, not a contradiction. The DAG statement says "on the state and the five changes of GaugeCostDistance extended by filled marks". The module of DER-97 has four changes; the fifth change, filling, is added in this module (`FStep`, `TStep`). The DAG's own later sentence on the minima lists the five correctly. Correct reading, used in this paper: the four changes (add a term, add an assertion between present terms, remove an asserted atom, identify two different present terms) come from `GaugeCostDistance` (DER-97, on the DER-88 carrier); `FilledMarkCost` adds filling as the fifth change. The DAG opening is to be corrected to that wording. Every theorem name in the DAG statement is declared in the Lean file and the statements read for this paper agree with the DAG wording.
