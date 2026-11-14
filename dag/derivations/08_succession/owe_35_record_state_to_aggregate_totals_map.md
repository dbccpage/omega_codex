---
id: "OWE-35"
code: "RECORD-STATE-TO-AGGREGATE-TOTALS-MAP"
title: "Map From the Leftover-Record State to Aggregate Totals Compatible With the Change Steps and Potential"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "OPEN_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-144"
  - "DER-145"
children: []
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-35: Map From the Leftover-Record State to Aggregate Totals Compatible With the Change Steps and Potential

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Two change systems are carried separately:

- pair level: record states `RSt` with changes `Step16` and a potential (`FeedbackRecordCost`,
  DER-144);
- aggregate level: `Totals` (term count `n`, count of `r` assertions, count of `s` assertions,
  record length `l`) with its own `Step`, `Run` and potential (`AdmissionCount`, DER-70).

Owed: a map `totals : RSt -> Totals` with two statements:

1. every change `Step16 s t` is sent to an aggregate change from `totals s` to `totals t`;
2. the aggregate potential of `totals s` equals the record potential of `s`.

In plain English: show that counting a record state really is the aggregate state, and that a
change of the one is a change of the other.

## §2. Why It Is Owed

Both sides state a "fewest changes equals potential" minimum and a "mass never falls" bound, and
they look alike, but neither module imports the other. The source projects the sixteenth step to
the ninth step, not to the aggregate step, so the link was never made there either. Without the
map, results on `Totals` cannot be quoted for record states: DER-145 cites the aggregate mass
bound as an analogue and does not use it.

Admission while open (`record_totals_map_admission`): the pair-level change class and the
aggregate change class are two separately declared change systems, and the identification of
aggregates with record states is a chosen reading.

## §3. Partial Results Already Carried

Pair level, in `lean4/WitnessedDifference/FeedbackRecordCost.lean` (DER-144):
`fewest_changes16` (the minimum from the empty state is the potential), `reach16_potential_le`,
`step16_proj` (a `Step16` from a well-formed state projects to a step of the state without a
record), `step16_mass_le`, `reach16_mass_le`.

Pair level, in `lean4/WitnessedDifference/FeedbackRecordReach.lean` (DER-145): `one_way16`,
`no_run_ara16_to_oneTerm16`, which use the mass bound.

Aggregate level, in `lean4/WitnessedDifference/AdmissionCount.lean` (DER-70):
`potential_is_exact_aggregate_minimum`, `every_run_mass_monotone`.

No declaration relates `RSt` to `Totals`.

## §4. What Would Discharge It

Either of:

- a core-only Lean definition of `totals` with a theorem that every `Step16` maps to an aggregate
  `Step` and that the potentials agree;
- a decided mismatch: a `Step16` with no aggregate counterpart, stated with its comparison class.

Identification is the case to watch: on the record it acts on pairs (the sum reading), and whether
that is one aggregate step is exactly what has to be checked.

## §5. Admission and Neighbours

Admissions named by the DAG node: `record_totals_map_admission`.

Admission defined by this node: `record_totals_map_admission`.

Edges:

- from `DER-144` (motivates_bridge): The record-state change minimum is carried without any map to the aggregate totals.
- from `DER-145` (motivates_bridge): One-way reachability on the record state uses the mass bound, with the aggregate analogue cited and not imported.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: H3V7N5QF@e38945d `lean4/Sixteenth/Step.lean` and `Cost.lean` (the source
projects to the ninth step, not to the aggregate step); `WAVE3_REPORT.md` section 8
(FeedbackRecordCost, FeedbackRecordReach).

## §7. What Is Not Claimed

- No map is claimed and no mismatch is claimed.
- The similarity of the two minima is not offered as evidence that the map exists.
- Nothing is said about the exchange of the two relations on either side.

## §8. Discrepancies

None found: every Lean name this paper cites as carried was checked against the named source file, and the items the node lists as not carried were checked to be absent.
