---
id: "OWE-26"
code: "FEEDBACK-RECORD-CARRYING-CRITERION-SUFFICIENCY"
title: "Sufficiency of the carrying criterion for reachability between feedback record states"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-145"
  - "DER-144"
children: []
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-26: Sufficiency of the carrying criterion for reachability between feedback record states

**Checked result at DER-16109.** For well-formed feedback-record states g and h, g reaches the exact target h if g has no terms, or if some bounded map of its terms sends to each pair at most its multiplicity in h. The proof realizes the map by additions and identifications, then reconstructs both ordered lists. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Carrier: the record state `RSt` of `WitnessedDifference.FeedbackRecordCost` (a two-relation state
with a record of leftover pairs), runs `Reach16 g h k` of `k` changes, and
`mass = |assertions| + |record|`.

The carrying criterion for a pair of states `(g, h)`: either `g` has no terms, or there is a map
`f` from the terms of `g` to the terms of `h` that sends, onto every pair of `h`, at most that
pair's mass (assertions plus recorded pairs, counted after `f`).

Owed statement (sufficiency): for `g` and `h` both well formed, if the carrying criterion holds
then there is `k` with `Reach16 g h k`.

In plain English: if the content of `g` can be laid inside `h` without overfilling any pair, then
`h` can be reached from `g`.

## §2. Why It Is Owed

Reachability between two arbitrary record states is not characterised in Lean. What is carried is
a consequence of the necessary side only (mass never falls) and the special case of the empty
source. The source repository lists sufficiency as its open item O3: there the criterion was
compared with a 7-round bounded search on 27,889 ordered pairs of the 167 results within 3 terms
and 5 rounds. That is a finite check, not a statement for all states.

Until this is discharged, any use of the criterion enters as a hypothesis on the pair `(g, h)`
(admission `carrying_criterion_sufficiency_terms`).

## §3. Partial Results Already Carried

In `fm/lean/WitnessedDifference/FeedbackRecordCost.lean` (DER-144):

- `reach16_mass_le : Reach16 s t k -> s.mass <= t.mass`. The node is explicit that this follows
  from necessity of the criterion and is not that necessity: "reach implies a carrying map" and
  the source's diagonal-mass inequality are not carried.
- The empty-source case: `reach16_by_additions : g.WF -> Reach16 empty16 g g.potential` and
  `result16_iff : (exists k, Reach16 empty16 g k) <-> g.WF`.

In `fm/lean/WitnessedDifference/FeedbackRecordReach.lean` (DER-145): the one-way fixtures
(`one_way16`, `no_run_ara16_to_oneTerm16`) and the two-change cycles (`cycle2_term`,
`cycle2_of_assertion`).

Not carried: `reach16_admit_all` (admitting every leftover reaches an empty-record state). It is
named in the module text of DER-145 as not carried and no theorem of that name exists in either
file.

## §4. What Would Discharge It

Either of:

- a core-only Lean theorem of the shape above. The node sketches the route: identifications along
  `f`, added terms, removal of every assertion, direct addition of the missing mass, and admission
  of the wanted multiplicities;
- a carried countermodel of the criterion (two well-formed states satisfying it with no run
  between them).

A discharge should also say whether the criterion is then exact (necessity through a carrying map
is a separate statement that is also not carried).

## §5. Admission and Neighbours

Admissions named by the DAG node: `carrying_criterion_sufficiency_terms`.

Admission defined by this node: `carrying_criterion_sufficiency_terms`.

Edges:

- from `DER-145` (motivates_bridge): The reachability module carries one-way fixtures and the empty-source case but not reachability between two arbitrary states.
- from `DER-144` (motivates_bridge): The cost module carries the mass monotonicity that gives necessity only.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: H3V7N5QF@e38945d `paper/sixteenth/claim_ledger.md` row O3 and
`paper/sixteenth/paper.md` section 13. The bounded-search figures (27,889 ordered pairs, 167
results, 3 terms, 5 rounds, 7-round search) are the source's and were not recomputed here.

## §7. What Is Not Claimed

- Sufficiency is not claimed. Necessity through a carrying map is not claimed either; only the
  mass consequence is carried.
- The finite agreement in the source is not evidence for all states and is not restated as a
  result of this repository.
- The record is a list of pairs counted by occurrence and admission is typed as an assertion
  addition with a recorded pair; a discharge on another reading of the record would be a different
  statement.

## §8. Discrepancies

None found: every Lean name this paper cites as carried was checked against the named source file, and the items the node lists as not carried were checked to be absent.
