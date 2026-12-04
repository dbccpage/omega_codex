---
id: "OWE-42"
code: "TWO-RELATION-COST-ADDITIVITY-WITH-GIVEN-NAMES"
title: "Additivity of change cost per relation on states with two given names, and reachability by the r part"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-99"
children: []
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-42: Additivity of change cost per relation on states with two given names, and reachability by the r part

**Checked result at DER-16108.** The two named terms follow the same identification as the assertion endpoints. The total potential is the DER-95 named cost of the r listing plus the number of s atoms. A run exists exactly when one exists on the r parts using r assertions only, for well-formed targets. The proof rebuilds the exact ordered lists with multiplicity. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting to be built: a two-relation state carrier with terms, two named terms `a` and `b`, and
assertions of two relations `r` and `s`, with the legacy given-pair loss count.

Owed:

1. `costA g`, defined as size plus two for each destroyed given, equals the cost of the `r`-part
   of `g` plus the number of `s` atoms of `g`;
2. a well-formed `g` is reachable from a well-formed `s` by finite sequences of changes iff the
   `r`-part of `g` is reachable from the `r`-part of `s`.

Stated in full. Task: reach `g` from the given state. Comparison class: finite sequences of the
four changes on the two-relation carrier. Cost measure: the number of changes.

In plain English: with two names given, the second relation costs one change per atom and does
not affect what can be reached.

## §2. Why It Is Owed

The two halves exist on different carriers and have not been joined. Additivity of the least
change count is carried with nothing given (no names). The destroyed-given cost is carried on one
relation with two names. The legacy theorems are on a carrier that has both.

Admission (`eighth_seed_named_forms_terms`): none is used by the carried results. The
statements with names are an extension of the carrier by two names and a second relation, chosen
where used.

## §3. Partial Results Already Carried

In `fm/lean/WitnessedDifference/TwoRelationChangeCost.lean` (DER-99), nothing given:
`cost_adds_up` (for a well-formed `g` and a relation `q`: the least change count from empty to
`g` equals the least change count of the `q`-part plus the number of atoms of the other
relation). Beside it, `cost_not_sum_of_parts` (the two single-relation minima add up to the
two-relation minimum plus the number of terms, which both parts count).

In `fm/lean/WitnessedDifference/ObstructionReadings.lean` (DER-95), one relation with two names:
the definitions `costA`, `costB` and the lower bounds `cost_lower_bound_A`, `cost_lower_bound_B`.

No carrier in the repository has both a second relation and the two names, so neither owed
statement can be typed today.

## §4. What Would Discharge It

Core-only Lean theorems of the stated shapes on a carrier combining the two-relation state of
`TwoRelationChangeCost` with the named terms of `ObstructionReadings`.

Item 1 depends on what "the cost of the `r`-part" means with names given. If it is the exact
minimum, it leans on OWE-41 (attainment for every target). OWE-41 as originally worded is refuted
on listings, checked in Lean by `owe41_counterexample`
(`fm/lean/WitnessedDifference/Owe41Counterexample.lean`), and its corrected form is open; a
discharge of item 1 should say which reading it uses, and under the exact-minimum reading it
needs a corrected OWE-41 first.

## §5. Admission and Neighbours

Admissions named by the DAG node: `eighth_seed_named_forms_terms`.

Admission defined by this node: `eighth_seed_named_forms_terms`.

Edges:

- from `DER-99` (motivates_bridge): TwoRelationChangeCost carries additivity only with nothing given and leaves the forms with two given names open.

Contextual relationship with DER-95, exposed here and not recorded as an edge. The node's statement cites DER-95 alongside DER-99: DER-99 carries the half with a second relation and nothing given (`cost_adds_up`), and DER-95 (`WitnessedDifference.ObstructionReadings`) carries the half with two names on one relation: the cost definitions `costA`, `costB` and the lower bounds `cost_lower_bound_A`, `cost_lower_bound_B` on `Reach17`. The two halves are on different carriers, and no theorem joins them; that join is exactly what this node owes. DER-95 is therefore the source of the named-cost definitions the owed item 1 reads, and its attainment question is OWE-41. It is not a completed bridge: no statement of this node follows from DER-95 today, and nothing is imported from it into a combined carrier, because no combined carrier exists. DER-99 is the one recorded parent (`motivates_bridge`). No DAG edge from DER-95 is added or proposed here.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: H3V7N5QF@e38945d `lean4/Eighth/Cost.lean` (`costA8_eq`) and
`lean4/Eighth/Reach.lean` (`reach8_iff_r`); `WAVE2_REPORT` section 8 item 2.

## §7. What Is Not Claimed

- Neither statement is claimed.
- `cost_adds_up` is not offered as the named case: it has nothing given.
- No statement is made about obstructed changes on the combined carrier.

## §8. Discrepancies

None in the Lean names: `cost_adds_up`, `costA` and `costB` exist as cited.

One structural note on the DAG, not a contradiction. The node's statement cites DER-99 and DER-95
as carrying the two halves; its only incoming edge is from DER-99. The DER-95 relationship is
exposed in §5 as context; the bridge between the two halves stays owed.
