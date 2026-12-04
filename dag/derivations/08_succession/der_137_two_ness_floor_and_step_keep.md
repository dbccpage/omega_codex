---
id: "DER-137"
code: "L57-TWO-NESS-FLOOR-AND-STEP-KEEP"
title: "Two-Ness Floor of Four Events Over All Accepted Histories, Step Keep and Loss, and Representative Lists"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.TwoNessFloor"
lean_file: "fm/lean/WitnessedDifference/TwoNessFloor.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_two_ness_floor_verification.json"
parents:
  - "DER-106"
  - "DER-73"
  - "OWE-01"
  - "OWE-04"
  - "OWE-03"
children:
  - "OWE-27"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_two_ness_floor_mutations.rs"
ledger_rows:
  - "N26"
  - "N29"
  - "N30"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-137: Two-Ness Floor of Four Events Over All Accepted Histories, Step Keep and Loss, and Representative Lists

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: structural obstruction.

`RungIso.HoldsTwo r` is the proposition that the regime `r` separates two of its data (read over
well-formed contexts). In plain English: how many events does it take to get a regime that tells
two things apart, and which events can undo that?

Minimum. Task: reach a regime for which `HoldsTwo` holds. Comparison class: all accepted replay
histories from the stated base. Cost measure: the number of events. Values:

- from `genesisRegime`: 4, attained;
- from `baseR2L` and from `baseR2F`: 2, attained.

Keep and loss. Any accepted event other than an instance admission or a uniform-rule admission
keeps two-ness (so supply, datum, form and impose events keep it). An instance admission can lose
it; a uniform rule on the only form loses it.

Representative lists. A list of pairwise-separable data covering every datum up to collapse is
carried along an isomorphism with the same length; two entries give two-ness; with no instances
the one-entry list `[0]` is a cover and two-ness fails.

Boolean reading. Under `wf`, `holdsTwoBool r = true` implies `HoldsTwo r`, so the floor 4 also
holds for the Boolean reading. The converse fails.

## §2. Derivation

Necessary parts. `holdsTwo_parts : HoldsTwo r -> 2 <= r.data and 1 <= |forms| and 1 <= |insts|`
(no well-formedness hypothesis).

Potentials. `parts r = data + |forms| + |insts|` and `formInst r = |forms| + |insts|`. One
accepted event raises each by at most one: `insertNew_length_le_succ`, `step_counts_le`,
`step_parts_le`, `step_formInst_le`. Along a history (`replay_measure_le`, generic):
`replay_parts_le : parts t <= parts b + |h|`, `replay_formInst_le`.

Floor from genesis. `parts genesisRegime = 0` and `HoldsTwo t` forces `parts t >= 4`, so
`twoness_needs_four : replayRung h genesisRegime = some t -> HoldsTwo t -> 4 <= |h|`.
Attainment: `twoness_floor_attained` (the four-event history `twoNessFromEmpty4` reaches
`twoPoint`, and `twoPoint_holdsTwo`).

Floor from a base. `twoness_floor_from_base : 2 <= formInst b + |h|`, hence
`twoness_needs_two_from_R2L`, `twoness_needs_two_from_R2F`; attained by the two-event history
`twoNessFromR2L2` (`twoness_from_R2L_attained`, `twoness_from_R2F_attained`).
`base_history_rejected_from_genesis`: that two-event history is rejected from `genesisRegime`.

Step keep. `holdsTwo_extend` (with `getD_append_lt_list`): two-ness survives raising the datum
count and appending forms when instances and rules are unchanged. `holdsTwo_step_keep`: an
accepted event that is not `admitInst` and not `admitRuleAll` keeps `HoldsTwo`.

Loss. `not_holdsTwo_of_rule_covers` (every form under a uniform rule means no two-ness).
`twoness_lost_by_inst`: on `twoPoint` (well-formed, two data) admitting the instance `(0, [1])`
loses it. `twoness_lost_by_rule_single_form`: with exactly one form, `admitRuleAll 0` loses it;
`twoness_lost_by_rule` is the instance on `twoPoint`. Negative fixture
`rule_loss_needs_single_form`: with more forms a rule admission can keep two-ness.

Representative lists. `reps_iso : Reps r l -> Reps s (l.map sigma.dmap)` with equal length;
`holdsTwo_of_reps`; `reps_of_no_insts`; `no_twoness_without_insts`; `reps_twoPoint`; negative
fixture `reps_length_one_no_twoness`.

Boolean reading. `holdsTwoBool_to_holdsTwo` (needs `wf`), `bool_floor`. Negative fixtures:
`readings_differ_wf` (a well-formed regime with `HoldsTwo` and `holdsTwoBool = false`),
`readings_differ_not_wf`, `readings_differ_not_wf_regime` (without `wf` the Boolean can be true
while `HoldsTwo` fails).

## §3. Lean Correspondence

Module `WitnessedDifference.TwoNessFloor` in `fm/lean/WitnessedDifference/TwoNessFloor.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_two_ness_floor_verification.json`: 36 theorems, axiom tally Quot.sound, propext: 31; propext: 5. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 36 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`holdsTwo_parts`, `insertNew_length_le_succ`, `step_counts_le`, `step_parts_le`, `step_formInst_le`, `replay_measure_le`, `replay_parts_le`, `replay_formInst_le`, `twoness_needs_four`, `twoness_floor_from_base`, `twoness_needs_two_from_R2L`, `twoness_needs_two_from_R2F`, `getD_append_lt_list`, `twoPoint_holdsTwo`, `holdsTwo_extend`, `twoness_floor_attained`, `twoness_from_R2L_attained`, `twoness_from_R2F_attained`, `base_history_rejected_from_genesis`, `holdsTwo_step_keep`, `not_holdsTwo_of_rule_covers`, `twoness_lost_by_inst`, `twoness_lost_by_rule_single_form`, `twoness_lost_by_rule`, `rule_loss_needs_single_form`, `reps_iso`, `holdsTwo_of_reps`, `reps_of_no_insts`, `no_twoness_without_insts`, `reps_twoPoint`, `reps_length_one_no_twoness`, `holdsTwoBool_to_holdsTwo`, `bool_floor`, `readings_differ_wf`, `readings_differ_not_wf`, `readings_differ_not_wf_regime`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_two_ness_floor_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`, `S5_additive_cost_target`.

Edges:

- from `DER-106` (derives): Imports RungIso: HoldsTwo, Iso, separable_iso, collapsed_iso, step_cases, exhausted_of_no_inst.
- from `DER-73` (extends_to): Sits beside WdpBatch11 two-ness stage bounds; states the floor for every accepted history under the Prop reading instead of two listed histories under the Boolean reading.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): HoldsTwo quantifies over well-formed contexts of a regime. The floor ranges over stepRung and replayRung histories.
- from `OWE-03` (requires_admission): The floor is a minimum of an event count.
- to `OWE-27` (motivates_bridge): The module carries representative lists along Iso and records that equal length of two lists of one regime is not shown.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/second_profile/lean/SecondProfile/Stage.lean`, `Keep.lean`, `Classes.lean`.

Differences recorded in the node: the kernel and `Iso` come from `RungIso` and `WdpBatch9`; the
step bound is stated for two measures; `holdsTwo_iso` is cited from `RungIso`, not restated.
Relation to `WdpBatch11.rung9_twoness_observational_classes_and_stage_bounds` (DER-73): that
theorem checks two listed histories under the Boolean unary reading by decision; here the reading
is the proposition `HoldsTwo` and the bound covers every accepted history.

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: carrier `RungRegime` with `Nat`-indexed
  data; `DecidableEq` through `insertNew`; the readout `derivableRung`; a supplied `Iso` in
  `reps_iso`; the potential functions `parts` and `formInst`.
- The minima are for accepted histories from three named bases only. Floors for other bases, or
  for histories with rejected events, are open (node).
- Open (node): counting observational classes as a number; the converse of
  `holdsTwoBool_to_holdsTwo`. That two representative lists of one regime have equal length is
  not shown (OWE-27).
- `holdsTwo_step_keep` is about pairs of data, not about exhaustion of a form; the form-level
  step-keep statements are OWE-40.
- "Two-ness" here is a property of a regime under a chosen readout. It is not the number two
  recovered from succession.

## §7. Discrepancies

No disagreement in content, and this node is not a DAG/Lean mismatch. The attribution note below is kept so that each fact is read off the theorem that states it: the DAG statement says an instance or a uniform
rule can lose two-ness "on a well-formed two-datum regime" and cites `twoness_lost_by_inst`,
`twoness_lost_by_rule` and `twoness_lost_by_rule_single_form`. Only `twoness_lost_by_inst` states
`wf twoPoint` and `twoPoint.data = 2` in its conclusion; `twoness_lost_by_rule` is about the same
regime `twoPoint` but does not restate those two facts, and `twoness_lost_by_rule_single_form`
has the hypothesis `r.forms.length = 1` and no well-formedness hypothesis. The Lean statements are
not weaker than the DAG text read together: well-formedness and the two data come from
`twoness_lost_by_inst` about the same regime, and the single-form rule result carries its own
hypothesis `r.forms.length = 1`.
