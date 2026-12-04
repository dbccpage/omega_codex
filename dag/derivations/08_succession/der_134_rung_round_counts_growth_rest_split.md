---
id: "DER-134"
code: "L57-RUNG-ROUND-COUNTS-GROWTH-REST-SPLIT"
title: "RungRegime History Round Counts: Growth and Rest Split, No Return and Recurrence on a Clean Base, Naming Bounds"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
lean_module: "WitnessedDifference.RungRoundCounts"
lean_file: "fm/lean/WitnessedDifference/RungRoundCounts.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_rung_round_counts_verification.json"
parents:
  - "DER-106"
  - "DER-73"
  - "OWE-01"
  - "OWE-04"
children:
  - "DER-139"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_rung_round_counts_mutations.rs"
ledger_rows:
  - "N12"
  - "N30"
  - "N32"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-134: RungRegime History Round Counts: Growth and Rest Split, No Return and Recurrence on a Clean Base, Naming Bounds

- **Statement** For any successful native replay, the list of closed gaps has length equal to the increase in the datum count. The sum of the gap entries and final tail equals the increase in total regime size less that datum increase.

- **Holds On (Terms)** The node holds on `S0_lean_core_host`, `M2_indexed_context_family` and `M3_step_history_dynamics`. The count uses the supplied CHANGING reading on a finite list of events from a specified base. A rest round changes the regime while its datum count stays fixed. Counts take values in the host type `Nat`.

- **Discharges / Extends** S6.2 connects the existing Batch 11 duration fold to the round-count theorems for every successful replay. The primary module supplies the counts, their split, and the condition that pins a rest round after the second growth. The new proof also excludes a decoder for the entire duration vector from the final regime, even with genesis fixed.

- **Counterexamples / Excluded Scope** Two different placements of one form give the same ending and the same total number of rest rounds. A physical clock, an enacted history, and realizability of arbitrary gap vectors remain separate questions.

- **Lean / Rust / Receipt Pointers** [Duration proof](../../../lean4/OmegaCodexEschaton/SuccessionDuration.lean) · [Compiler receipt](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/succession_duration.json) · [Lesson and research map](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Succession_and_Duration.md). The new result has a scoped Lean receipt.

countermodel: Starting at genesis, datum–form–datum and datum–datum–form reach two data with the same single unary form. Their (closed gaps, tail) outputs are ([0,1],0) and ([0,0],1).

obstructs: A single function on final regimes cannot recover the full duration vector on all successful histories from genesis.

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction.

Carrier: `WdpBatch9.RungRegime` (a datum count, forms, instances, rules, requirements), changed
by `stepRung` on one `RungEvent` and by `replayRung` on a history. `rungElems r` is the element
count of a regime.

One recursion `tally w b h` sums a step weight `w r r'` along the replay of `h` from `b`. Four
weights give four counts of rounds:

- `growths`: the datum count rises;
- `rest`: the regime changes and the datum count does not;
- `changes`: the regime changes (the CHANGING reading of a round);
- `after t`: rest rounds taken while the regime has more than `t` data.

In plain English: every accepted event is a stutter, a growth or a rest round, each non-stutter
adds exactly one element, and so the counts are fixed by where the history starts and ends:

    r.data      = b.data      + growths b h
    rungElems r = rungElems b + growths b h + rest b h
    changes b h = growths b h + rest b h.

Consequences: after a changing first event, no later regime is isomorphic to the base; a regime
that recurs up to isomorphism recurs exactly, with a remainder that changes nothing; two histories
from one base to isomorphic regimes have the same three counts. A naming readout is bounded by
the rest rounds taken late.

## §2. Derivation

Recursion helpers. `tally_cons`, `tally_cons_none`, `replay_cons_some`, `replay_cons_none`.

Step classification. `step_parts`: an accepted step gives `r' = r`, or data and elements both
`+1`, or data equal and elements `+1`. `step_kinds` adds the values of the four weights in each
case (stutter: all 0; growth: `growthW = changeW = 1`; rest: `restW = changeW = 1`).

Counts. `growths_counted`, `rest_counted` (the two displayed equalities, by induction on the
history). `changes_eq_growths_add_rest`. `elems_eq_base_add_changes` is the unsplit law
`rungElems r = rungElems b + changes b h`, derived from the split as a helper. `tally_append`:
counts of a concatenation add. `still_of_no_changes`: zero changes means `r = b`.
`growths_rest_from_regimes` identifies the two counts with `WdpBatch11.growthCountFromState b r`
and `restSumFromState b r`; `changingCount_eq_changes` identifies `changes` with
`WdpBatch11.changingCount` on replayable histories (as an `Option`).

Classes on a `RungIso.Clean` base. `no_return_class`: `stepRung b e = some b'`, `b' != b`,
`replayRung h b' = some r` and an `Iso r b` give `False`. `recurrence_is_stutter`: if the regime
after `h1 ++ h2` is `Iso` to the regime after `h1`, they are equal and `changes r1 h2 = 0`.
`counts_of_class`, `counts_of_class_genesis`: equal `changes`, `growths`, `rest` for two histories
to `Iso` regimes. These use `RungIso.no_return_to_class`, `components_iso`, `size_iso`,
`clean_replay`, `replay_append` (DER-106).

Without the Clean hypothesis. An extension relation `Ext b r` (data and form counts do not fall;
instances, rules and requirements of `r` are those of `b` plus a repeat-free list of new,
in-range entries) is reflexive, transitive and kept by steps and replays: `Ext.refl`,
`Ext.trans`, `Ext.step`, `Ext.replay`, with helpers `exists_nodup`, `added_eq_gen`, `inI_mono`,
`inF_mono`, `inQ_mono`, `nodup_trans`, `sortPair_in`. `elems_iso_of_reach`: two regimes reached
from one base and `Iso` to each other have equal element counts. Hence
`counts_of_class_noclean`, `recurrence_noclean`, `no_return_noclean` for every base.

Naming. `naming t r` counts instances with an argument at or above `t` plus requirements with
second datum at or above `t`. `filter_length_snoc`, `naming_snoc_inst`, `naming_snoc_req`,
`naming_step : naming t r' <= naming t r + afterW t r r'`, `after_le_rest`,
`naming_bounded : naming t r <= naming t b + after t b h` (no well-formedness hypothesis).
`tail_forced`: if the base names nothing and the regime reached names as many as there are rest
rounds, every rest round was taken after `t`. `pinned_by_requirement`: every history from
`genesisRegime` to `baseR2L` has `rest = 1` and `after 1 = 1`.

Fixtures: `split_fixture`, `pinned_fixture`, `naming_bound_attained`, `no_return_instance`,
`recurrence_instance`, `recurrence_applies`, `counts_of_class_instance`,
`counts_of_class_applies`. Negative fixtures: `split_fixture` (the element count differs from base
plus growths, so the rest term is needed), `tail_needs_empty_base_naming`,
`no_return_needs_change` (a stutter step, with the identity `Iso`).

## §3. Lean Correspondence

Module `WitnessedDifference.RungRoundCounts` in `fm/lean/WitnessedDifference/RungRoundCounts.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_rung_round_counts_verification.json`: 51 theorems, axiom tally Quot.sound, propext: 40; none: 1; propext: 10. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 51 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`tally_cons`, `tally_cons_none`, `replay_cons_some`, `replay_cons_none`, `step_parts`, `step_kinds`, `growths_counted`, `rest_counted`, `changes_eq_growths_add_rest`, `elems_eq_base_add_changes`, `tally_append`, `still_of_no_changes`, `growths_rest_from_regimes`, `changingCount_eq_changes`, `no_return_class`, `recurrence_is_stutter`, `counts_of_class`, `counts_of_class_genesis`, `filter_length_snoc`, `naming_snoc_inst`, `naming_snoc_req`, `naming_step`, `after_le_rest`, `naming_bounded`, `tail_forced`, `pinned_by_requirement`, `split_fixture`, `pinned_fixture`, `tail_needs_empty_base_naming`, `naming_bound_attained`, `no_return_instance`, `no_return_needs_change`, `recurrence_instance`, `recurrence_applies`, `counts_of_class_instance`, `counts_of_class_applies`, `exists_nodup`, `added_eq_gen`, `inI_mono`, `inF_mono`, `inQ_mono`, `Ext.refl`, `nodup_trans`, `Ext.trans`, `Ext.step`, `Ext.replay`, `sortPair_in`, `elems_iso_of_reach`, `counts_of_class_noclean`, `recurrence_noclean`, `no_return_noclean`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_rung_round_counts_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `M2_indexed_context_family`, `M3_step_history_dynamics`.

Edges:

- from `DER-106` (derives): Imports RungIso: Iso, Clean, step_cases, components_iso, size_iso, clean_replay, no_return_to_class, replay_append, base_regimes_clean.
- from `DER-73` (derives): Uses WdpBatch11 changingCount, growthCountFromState and restSumFromState (through RungIso); the growth/rest split refines its CHANGING and duration readings.
- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `OWE-04` (requires_admission): RungIso.Iso and Clean read regimes through the indexed context family of RungIso. stepRung and replayRung index regimes by event histories; the counts are over histories.
- to `DER-139` (derives): imports WitnessedDifference.RungRoundCounts (same wave) and builds on its declarations

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of 19L57G1@217130a
`research/second_duration/lean/SecondDuration/{Rounds,Gaps}.lean` and
`research/second_class/lean/SecondClass/{Rounds,Recur}.lean`.

Differences recorded in the node: four recursions become one weighted recursion;
`growths_given_base` and `rest_given_base` become explicit equalities with `WdpBatch11`
functions; `replayE_split` is cited as `RungIso.replay_append`; `counts_not_of_class` is not
carried (a duplicate of `WdpBatch11.rung6_succession_element_count_and_countermodels`).

## §6. Limits and What Is Not Claimed

- Admissions without a catalog key, named in the node: the CHANGING reading of a round; the
  carrier `RungRegime`; the naming readout with a supplied threshold `t`; a supplied `Iso`; the
  Clean base hypothesis of the legacy-form theorems; `DecidableEq RungRegime`.
- No minimum is stated. `naming_bounded` is an upper bound; `pinned_by_requirement` is an equality
  attained on `pinned_fixture`.
- The counts are of rounds in a supplied history. Nothing says a history occurs, and the counts
  live in the host's `Nat`; the naturals are used, not recovered.
- The primary module omits the duration vectors and "during" counts of the source's `Gaps.lean`. S6.2 treats the native segment vector in the companion module named above.
- The headline unsplit succession law with its countermodels belongs to DER-139.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
