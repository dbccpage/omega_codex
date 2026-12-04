---
id: "DER-96"
code: "H3V-OBSTRUCTION-PROTOCOL-WITNESSES-REFUSAL-MEMORY-GUARD-BYPASS"
title: "Refusal Memory and Cross-Relation Guard: Two Obstruction Protocols and What Each Does Not Keep Out"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
lean_module: "WitnessedDifference.ObstructionProtocolWitnesses"
lean_file: "fm/lean/WitnessedDifference/ObstructionProtocolWitnesses.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_protocol_witnesses_verification.json"
parents:
  - "OWE-01"
  - "OWE-03"
  - "OWE-04"
  - "DER-88"
  - "DER-09"
  - "DER-95"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_obstruction_protocol_witnesses_mutations.rs"
ledger_rows:
  - "N04"
  - "N12"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-96: Refusal Memory and Cross-Relation Guard: Two Obstruction Protocols and What Each Does Not Keep Out

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: operational specification of two protocols, with countermodels. Nothing is performed.

Protocol 1, refusal memory, on the carrier of DER-95. A `RefusalSt` is a state plus a list of
refused changes. One attempt (`StepRM`) does one of three things: a change that is not
M1-obstructed is performed; an obstructed change not on the list is refused and put on the list;
a change that is on the list is performed, obstructed or not. Every performed change empties the
list. `ReachRM rs rs' n` is `n` attempts.

In plain English: remembering a refusal and yielding on the second request delays an obstructed
change by exactly one attempt and does not keep it out.

- From a loop-free state a loop is entered only by performing a remembered change.
- An obstructed change not on the list is performed by attempting it twice.
- Anything reached by `n` changes when obstructed changes are performed is reached under refusal
  memory in at most `2 n` attempts.
- Minimum. Task: from `givenA` with an empty list, reach a state asserting some `x r x`.
  Comparison class: all finite sequences of attempts (`ReachRM`) over every written change.
  Cost measure: number of attempts. Value: 2. On the same task the refuse reading `Reach17` has no
  sequence of any length and the perform reading `ReachAll` has one of length 1.

Protocol 2, cross-relation guard, on the two-relation carrier of DER-88 (`PairExcessCost`).
`StepG` is DER-88's `Step` except that `x q y` may be added only when `x q' y` is not asserted
for the other relation `q'`. In plain English: the guard keeps the two relations apart under
additions and removals, and one identification gets round it.

## §2. Derivation

Refusal memory. `written_spec` ties the written form of a change to `Step17`: performing the
written change gives the same result and `Obstructed` agrees with M1. `perform_loopFree`: an
unobstructed change keeps loop-freeness. `ReachRM.zero_eq`, `ReachRM.one_step` are structural.

`StepRM.loop_only_by_override`: if `rs.st` is loop-free and the next state has a loop, the attempt
was an override of some `c` on `rs.refused`. With an empty list that case is absent:
`one_attempt_no_loop`. `refusal_step_iff`:

    StepRM (s, R) (s, c :: R)  <->  Obstructed s c  and  c not in R.

`second_attempt_performs` gives the route explicitly: the refused step, then the performed step,
so `ReachRM (s, R) (perform s c, []) 2`. `performed_within_double`: from `ReachAll s t n` there is
`k <= 2 n` with `ReachRM (s, []) (t, []) k` (each obstructed change costs two attempts, each
unobstructed one costs one).

`two_attempt_difference` packs the minimum: (i) `Reach17 givenA t n -> not (HasXrx t)` for all
`t`, `n`; (ii) `ReachAll givenA oneLoop 1`; (iii) every `ReachRM rootA rs' n` with `HasXrx rs'.st`
has `2 <= n`; (iv) `ReachRM rootA (oneLoop, []) 2`. `two_attempt_add_loop` is a second route of
length 2 (adding `0 r 0`).

Negative fixtures: `one_attempt_fixtures` (a non-empty list, or a state that already has a loop,
each allow a loop after one attempt, so both hypotheses of `one_attempt_no_loop` are needed);
`attempts_exceed_changes` (a state reached in one attempt and by no `ReachAll` sequence, so
`performed_within_double` has no converse on listings); `idle_attempt` (`StepRM rootA rootA`, so
a number of attempts alone does not fix a route).

Guard. `StepG.toStep`, `ReachG.toReach`: guarded sequences are DER-88 sequences of the same
length. `StepGEdit` is `StepG` without identification (`StepGEdit.toStepG`,
`ReachGEdit.toReachG`). With `DisjointSupport G := forall a in G.A, a.partner not in G.A` and
`Overlapping` its negation (`disjoint_iff_not_overlapping`, no excluded middle):
`add_keeps_disjoint`, `StepGEdit.disjoint`, `ReachGEdit.disjoint`, hence
`overlapping_unreachable_without_identification : ReachGEdit empty H k -> not (Overlapping H)`.
`StepG.disjoint_or_identify`: a guarded change from a disjoint state lands disjoint unless it is
an identification.

Bypass. `sPre` has two terms, `0 s 0` and `1 r 1`. `sPre_reached : ReachGEdit empty sPre 4`.
`identification_bypasses_guard`: `sPre` is disjoint, identifying 0 and 1 is a guarded change, and
the result is DER-88's `pairState`, which is overlapping. `overlap_reached_from_empty`:
`ReachG empty pairState 5`, and no `ReachGEdit` sequence of any length reaches `pairState`.
`guard_blocks_addition`: the unguarded addition from `rLoop` to `pairState` is a `Step` and no
`StepG` joins the two states.

## §3. Lean Correspondence

Module `WitnessedDifference.ObstructionProtocolWitnesses` in `fm/lean/WitnessedDifference/ObstructionProtocolWitnesses.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_obstruction_protocol_witnesses_verification.json`: 28 theorems, axiom tally Quot.sound, propext: 15; none: 5; propext: 8. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 28 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`written_spec`, `perform_loopFree`, `ReachRM.zero_eq`, `ReachRM.one_step`, `StepRM.loop_only_by_override`, `one_attempt_no_loop`, `refusal_step_iff`, `second_attempt_performs`, `performed_within_double`, `two_attempt_difference`, `two_attempt_add_loop`, `one_attempt_fixtures`, `attempts_exceed_changes`, `idle_attempt`, `StepG.toStep`, `ReachG.toReach`, `StepGEdit.toStepG`, `ReachGEdit.toReachG`, `disjoint_iff_not_overlapping`, `add_keeps_disjoint`, `StepGEdit.disjoint`, `StepG.disjoint_or_identify`, `ReachGEdit.disjoint`, `overlapping_unreachable_without_identification`, `guard_blocks_addition`, `sPre_reached`, `identification_bypasses_guard`, `overlap_reached_from_empty`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_obstruction_protocol_witnesses_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S4_retention_state_bit`, `M1_carrier_multiplicity`, `M3_step_history_dynamics`.

Edges:

- from `OWE-01` (requires_admission): ObstructionProtocolWitnesses requires the Lean core host S0_lean_core_host.
- from `OWE-03` (requires_admission): ObstructionProtocolWitnesses requires the retention admission S4_retention_state_bit: a result carries the list of the changes refused there.
- from `OWE-04` (requires_admission): ObstructionProtocolWitnesses requires step history dynamics M3_step_history_dynamics (ReachRM, ReachG, ReachGEdit) and inherits carrier multiplicity M1_carrier_multiplicity with the atom-list carrier of PairExcessCost.
- from `DER-88` (derives): ObstructionProtocolWitnesses imports PairExcessCost: its St, Step, Reach, Atom.partner, empty, oneTerm and pairState carry the cross-relation guard, with Atom.partner_ne, Atom.partner_eq_iff and mem_of_mem_del in the arguments. Neither its cost statements nor its relation Same are used.
- from `DER-09` (extends_to): DER-09's refusal modes have no mode in which a refused input is remembered and performed when attempted again. ObstructionProtocolWitnesses specifies such a mode on a different carrier and shows that it delays and does not keep out (two_attempt_difference, performed_within_double). RetentionAndRefusal is not imported.
- from `DER-95` (derives): ObstructionProtocolWitnesses imports ObstructionReadings: its St, changes, LoopFree, HasXrx, givenA, oneLoop, Step17, Reach17 and ReachAll carry the refusal-memory part, with hasXrx_identify_iff, loopFree_iff_not_hasXrx, no_xrx_unobstructed, perform_first_givenA, given_fixture, adding_xrx_obstructed and ReachAll.nodup in the arguments.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of H3V7N5QF@e38945d
`meta/next_ten/05-refusal-memory/derivation/Derivation.lean` and
`meta/next_ten/02-relation-cross-guard/derivation/Derivation.lean`, on carriers Omega already has
(DER-95 for refusal memory, DER-88 for the guard).

Differences recorded in the node: `StepRM` is a `Prop`; identification keeps one copy of each
pair; general statements replace instances at `givenA`; the two-attempt statement has a lower
bound over sequences of every length; the guard is on DER-88's carrier in place of the source's
`Step9` and multiplicity function; the disjointness class also contains removals;
`blocked_pair_cannot_add` and the read-backs `refusal_preserves_state`,
`refusal_accumulates_record` are not restated; reachability of `sPre` from empty is carried.

## §6. Limits and What Is Not Claimed

- Admissions outside the catalog, named in the node: reading M1 for `Obstructed`; the reading that
  every performed change empties the refusal list; the written form of a change; the guard as a
  side-condition of addition.
- The value 2 is a minimum for the stated task, class and measure only. The number 5 in
  `overlap_reached_from_empty` is the length of one witness sequence; no minimum is claimed for
  the guard.
- `performed_within_double` is an upper bound with both refusal lists empty; it has no converse
  (`attempts_exceed_changes`).
- OPEN (node): whether refusal memory and the perform reading reach the same states up to repeats
  in the listings.
- DER-88's cost statements and its relation `Same` are not used.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.
