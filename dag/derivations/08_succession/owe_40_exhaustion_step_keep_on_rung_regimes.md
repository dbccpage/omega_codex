---
id: "OWE-40"
code: "EXHAUSTION-STEP-KEEP-ON-RUNG-REGIMES"
title: "Exhaustion and distinguishing kept by supply, requirement, form and rule events on rung regimes"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-106"
children: []
ledger_rows:
  - "N12"
  - "N30"
  - "N32"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-40: Exhaustion and distinguishing kept by supply, requirement, form and rule events on rung regimes

**Checked result at DER-16106.** The permitted single events preserve exhaustion or distinguishing of the named form under their respective exclusions. Fresh forms are exhausted, the empty genesis has none, and admitting a unary form gives one. Four checked event witnesses start or end exhaustion. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting: `RungRegime`, `stepRung`, and for a form index `f` (in `WitnessedDifference.RungIso`,
DER-106):

- `Exhausted r f`: every well-formed context on form `f` reads every two admitted data alike;
- `Distinguishes r f`: some well-formed context on `f` reads two admitted data differently.

Owed, on `RungRegime`, for an event `e` with `stepRung r e = some r'` and `f` below the form
count of `r`:

1. if `e` is neither `admitDatum` nor `admitInst` then `Exhausted r f -> Exhausted r' f`;
2. if `e` is neither `admitInst` nor `admitRuleAll` then `Distinguishes r f -> Distinguishes r' f`;
3. a fresh form of a well-formed regime is exhausted;
4. `genesisRegime` has no admitted exhausted form (no `f` below its form count with
   `Exhausted genesisRegime f`);
5. one form admission of arity one from `genesisRegime` reaches a regime with an admitted
   exhausted form;
6. the four exhibits of the source in which a single event begins or ends exhaustion
   (`exhaustion_begun_by_inst`, `exhaustion_begun_by_rule`, `exhaustion_ended_by_datum`,
   `exhaustion_ended_by_inst`).

In plain English: say, event by event, which events can start or stop a form from telling data
apart.

## §2. Why It Is Owed

These are theorems of the legacy repository on the legacy carrier. Omega's `RungRegime` differs
from that carrier in its well-formedness clauses, so the statements do not transfer by citation;
they have to be restated and checked. The node calls the owed item "their statement on
`RungRegime`, one port".

What Omega has today is exhaustion at a fixed regime and its transport along an isomorphism, but
not how a single event changes it. The neighbouring step-keep theorem of DER-137 is about pairs of
data (`HoldsTwo`), not about a form.

Admission (`exhaustion_step_keep_terms`): none is used by the carried results. A use of these
step-keep statements before they are derived would assume an event-by-event analysis of
`Exhausted` on `RungRegime`.

## §3. Partial Results Already Carried

In `fm/lean/WitnessedDifference/RungIso.lean` (DER-106):

- `exhausted_iff_not_distinguishes : Exhausted r f <-> not (Distinguishes r f)`;
- `exhausted_of_rule` (a form under a uniform rule is exhausted);
- `exhausted_of_no_inst` (a form with no instance is exhausted);
- `exhausted_of_le_one` (every form of a regime with at most one datum is exhausted);
- `exhausted_iso` (transport along an `Iso`);
- `exhaustion_instances` (decided instances).

In `fm/lean/WitnessedDifference/TwoNessFloor.lean` (DER-137): `holdsTwo_step_keep`, a statement on
pairs of data, cited by the node as a neighbour and not as a partial result for forms.

Some owed items look close to carried ones (item 3 to `exhausted_of_no_inst`; item 4 to the
definition of `genesisRegime`, whose form list is empty), but no theorem of the owed shapes
exists in `RungIso`.

## §4. What Would Discharge It

Core-only Lean theorems of the stated shapes on `RungRegime`, each hypothesis stated as the
clause it reads; or a carried fixture showing that a legacy form fails on `RungRegime`, together
with the corrected statement.

## §5. Admission and Neighbours

Admissions named by the DAG node: `exhaustion_step_keep_terms`.

Admission defined by this node: `exhaustion_step_keep_terms`.

Edges:

- from `DER-106` (motivates_bridge): RungIso carries exhaustion and its transport along an Iso but leaves out how single events change exhaustion of a form.

Contextual relationship with DER-137, typed here and not recorded as an edge. DER-137 (`WitnessedDifference.TwoNessFloor`) carries `holdsTwo_step_keep`: for `stepRung r e = some r'` with `e` neither `admitInst` nor `admitRuleAll`, `HoldsTwo r -> HoldsTwo r'`. Its event hypotheses are those of owed item 2, but its object is a pair of data (`HoldsTwo`), not a form (`Distinguishes r f`). The relationship is therefore one of analogy of shape: a neighbouring step-keep statement on a different object. It is not a partial result for this node, not a proof dependency, and not a bridge that DER-137 motivates; no discharge of an owed item is obtained from it. Alongside it, DER-106 is the one recorded parent (`motivates_bridge`), because it carries the objects `Exhausted` and `Distinguishes` the owed items are about. No DAG edge from DER-137 is added or proposed; the four edge kinds of the DAG (`requires_admission`, `derives`, `motivates_bridge`, `extends_to`) would each say more than this contextual relationship.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: 19L57G1@217130a
`research/second_response/lean/SecondResponse/ExhaustStep.lean` (`exhausted_step_keep`,
`distinguishes_step_keep`, `fresh_form_exhausted`) and `Exhaust.lean`; `WAVE2_REPORT` section 8
item 2.

## §7. What Is Not Claimed

- None of the six items is claimed on `RungRegime`.
- That the legacy statements hold unchanged on `RungRegime` is not claimed; the node allows for a
  corrected statement.
- No link from exhaustion to two-ness beyond what `exhaustion_instances` decides is claimed.

## §8. Discrepancies

None in the Lean names: the six RungIso theorems and `holdsTwo_step_keep` exist as cited.

One structural note on the DAG, not a contradiction. The node's statement cites both DER-106 and
DER-137 as carrying related results, but its only incoming edge is from DER-106. This is
consistent with the statement's own remark that DER-137's theorem is not about a form; the
contextual relationship is typed in §5 and no proof-dependency edge is implied.
