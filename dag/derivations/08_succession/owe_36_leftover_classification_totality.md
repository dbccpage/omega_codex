---
id: "OWE-36"
code: "LEFTOVER-CLASSIFICATION-TOTALITY"
title: "Totality of the Three-Outcome Leftover Classification After an Identification or Removal"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-146"
children: []
ledger_rows:
  - "N27"
  - "N28"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-36: Totality of the Three-Outcome Leftover Classification After an Identification or Removal

**Checked result at DER-16102.** Every step has exactly one of the three leftover outcomes, including removals from ill-formed states. A removed assertion is restored up to renaming in one step exactly when both its endpoints were in range. The identification case decides the two bareness tests on endpoint lists. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting: the four-change system on the `PairExcessCost` carrier and the three-outcome leftover
classification of `WitnessedDifference.IdentificationUndo` (DER-146):

    Leftover.holds .nothingLeft G H :=  H.size = G.size + 1
    Leftover.holds .clearable   G H :=  H.size + 1 = G.size  and  Undone G H
    Leftover.holds .uncleared   G H :=  H.size + 1 = G.size  and  not (Undone G H)

where `Undone G H` says some one later change from `H` gives `G` up to renaming.

Owed (totality): for every change from `G` to `H`, at least one of the three outcomes holds.

In plain English: every change is classified. The carried theorems say the classes do not overlap
and say which class each kind of change lands in under hypotheses; they do not say that nothing
falls outside.

## §2. Why It Is Owed

Clearable and uncleared split on `Undone G H` against its negation. Asserting that one of them
holds for an arbitrary pair is excluded middle on `Undone`, which the allowed axioms (`propext`,
`Quot.sound`) do not give. The legacy classifier `leftoverOf` is a noncomputable function defined
by case split under `open Classical`; the node records that no Lean theorem of the source states
totality of the relation either.

Admission while open (`undone_excluded_middle_terms`): excluded middle on `Undone`, that is,
a decision of `Undone` for each pair of states.

## §3. Partial Results Already Carried

In `fm/lean/WitnessedDifference/IdentificationUndo.lean` (DER-146):

- the three cases: `addition_nothing_left`; `removal_clearable` (asserted atom, well-formed
  state); `identify_clearable_iff` and `identify_uncleared_iff` (distinct terms in range);
- exclusivity: two general exclusivity pairs, `outcomes_exclusive_nl_cl` (nothing left against
  clearable) and `outcomes_exclusive_cl_un` (clearable against uncleared). The third pair, nothing
  left against uncleared, is covered only by `addition_nothing_left` (after an addition) and
  `removal_only_clearable` (after a removal from a well-formed state); the remaining general
  argument for that pair is unformalised (DER-146 §2).

For identifications of distinct in-range terms totality would follow if `Bare G u or Bare G v`
were decided, since the two iff statements split on it; `Bare` is a membership statement about a
list of atoms. That is a remark of this paper, not a carried theorem. The node names a further
residue: a removal from a state that is not well formed, where `removal_clearable` does not apply
and `removal_needs_wf` shows the removal can fail to be cleared.

Finite evidence, not a theorem: the census DER-172 found every instance in exactly one outcome at
its bound (at most 4 terms, at most 3 assertions).

## §4. What Would Discharge It

A core-only Lean theorem of totality. The node suggests a route: a decision procedure for
`Undone` that enumerates the finitely many one-change successors of `H` and searches renamings.
With `Decidable (Undone G H)` in hand, totality is a case split with no classical axiom.

A discharge must cover removals from states that are not well formed, or state well-formedness as
a hypothesis and say so.

## §5. Admission and Neighbours

Admissions named by the DAG node: `undone_excluded_middle_terms`.

Admission defined by this node: `undone_excluded_middle_terms`.

Edges:

- from `DER-146` (motivates_bridge): The three outcomes are carried as a relation with exclusivity and the totality of the classification is not stated.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: H3V7N5QF@e38945d `lean4/Tenth/Step.lean` (`leftoverOf`); `WAVE3_REPORT.md`
section 8 (IdentificationUndo).

## §7. What Is Not Claimed

- Totality is not claimed.
- Decidability of `Undone` is not claimed; it is the suggested route.
- The census agreement of DER-172 is at a bound and is not a statement for all states.

## §8. Discrepancies

One item, inherited from DER-146 and relevant to this node's "already carried" list. The node
says DER-146 carries "pairwise exclusivity (outcomes_exclusive_nl_cl, outcomes_exclusive_cl_un)"; read it as exclusivity for two of the three pairs.
Those two theorems cover two of the three pairs of outcomes. The pair nothing-left against
uncleared has no general theorem in the module (it is immediate from the two size equations, and
is covered for additions by `addition_nothing_left` and for well-formed removals by
`removal_only_clearable`). A discharge of totality that wants "exactly one outcome" should state
that third exclusion too; until then the general argument for it is unformalised.

Otherwise every Lean name cited above was checked against the source file.
