---
id: "OWE-41"
code: "OBSTRUCTION-READINGS-COST-BOUND-ATTAINMENT-EVERY-TARGET"
title: "Attainment of the unobstructed change-count bound for every loop-free well-formed target"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "OPEN_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-95"
children: []
ledger_rows:
  - "N04"
  - "N12"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-41: Attainment of the unobstructed change-count bound for every loop-free well-formed target

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting: the carrier `St` of `WitnessedDifference.ObstructionReadings` (DER-95), unobstructed
sequences `Reach17 s t n`, the given states `givenA`, `givenB`, and the costs
`costA g = size g + 2 * (destroyed givens)`, `costB` likewise.

Owed: for every state `g` with `LoopFree g`, `WF g`, `g.a = 0` and `g.b = 0 or g.b = 1`, there is
`n` with `Reach17 givenA g n` and `n + 3 = costA g`; and the same for `givenB` with 4 and `costB`.

Stated in full. Task: reach `g` from `givenA`. Comparison class: finite sequences of changes none
of which is obstructed (`Reach17`). Cost measure: the number `n` of changes. With the carried
lower bound this would make `costA g - 3` the exact minimum over that class for every such `g`.

In plain English: the lower bound on the number of unobstructed changes is always met.

## §2. Why It Is Owed

DER-95 derives the lower bound for every reached state and attainment at two listed targets only.
The legacy proof of attainment for every target goes through a base step relation with an
embedding into the unobstructed sequences; Omega has no base step relation on this carrier, so
that proof cannot be ported as it stands.

Admission while open (`cost_bound_attainment_admission`): a base step relation with an embedding
into `Reach17`; where attainment is used before discharge it is an unpriced hypothesis per target.

## §3. Partial Results Already Carried

In `lean4/WitnessedDifference/ObstructionReadings.lean` (DER-95):

- lower bound for every reached state: `cost_lower_bound_A : Reach17 givenA t n -> costA t <= n + 3`
  and `cost_lower_bound_B : Reach17 givenB t n -> costB t <= n + 4`;
- attainment at two targets: `cost_bound_attained` (`cleared` with `n = 1`, `oneTerm` with `n = 2`);
- the class matters: `cost_bound_fails_A` (over all sequences, obstructed changes included, the
  inequality fails at `oneLoop`).

`fewest_cleared` and `fewest_oneTerm` give the exact minimum over all sequences at the same two
targets. `fewest_depends_on_listing` bears directly on this node: the fewest-changes value is a
property of a listing, and the state `clearedRev` it exhibits is a target of the owed statement
(see §8).

## §4. What Would Discharge It

The node asks for a core-only Lean theorem of the stated shape, by a direct construction of the
sequence on `St` lists (not through a base step), or a carried counterexample target.

See §8: on the list carrier the stated shape already has a counterexample target among the
module's own fixtures. A dischargeable form needs a hypothesis on the listing of `g`, or a
conclusion up to reordering of the listed terms. With that repair, the positive statement is
still open.

## §5. Admission and Neighbours

Admissions named by the DAG node: `cost_bound_attainment_admission`.

Admission defined by this node: `cost_bound_attainment_admission`.

Edges:

- from `DER-95` (motivates_bridge): ObstructionReadings carries the lower bound and attainment at two listed targets and leaves attainment at every loop-free well-formed target open.

No Lean file, module or receipt is attached to this node. Node doc reference: `research/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: H3V7N5QF@e38945d `lean4/Seventeenth/Embed.lean` (`fewest_changes17_A`,
`fewest_changes17_B`); `WAVE2_REPORT` section 8 item 2.

## §7. What Is Not Claimed

- Attainment for every target is not claimed.
- The four stated hypotheses are not sufficient on a list carrier (§8). This paper does not
  propose the replacement hypothesis as settled.
- Nothing is claimed for sequences with obstructed changes, where the bound itself fails.

## §8. Discrepancies

One substantive item. As written, the owed statement is refuted on the list carrier by theorems
DER-95 already carries. This is a hand computation from the Lean definitions plus one carried
theorem; it was not machine-checked here.

Take `g = clearedRev = ([1, 0], [], a = 0, b = 1)`, defined in the module. It satisfies the four
hypotheses of the owed statement: no pair is asserted, so `LoopFree`; both names are on listed
terms and there are no assertions, so `WF`; `g.a = 0`; `g.b = 1`. Its cost is

    costA clearedRev = size + 2 * lostA = (2 + 0) + 2 * miss clearedRev 0 1 = 2 + 2 * 1 = 4,

the same value as `costA cleared = 1 + 3` in `cost_bound_attained` (the two states have the same
number of terms and the same assertions and names). The owed statement would therefore need
`n = 1` with `Reach17 givenA clearedRev 1`. But `fewest_depends_on_listing` states
`not (ReachAll givenA clearedRev 1)`, and `Reach17.toReachAll` turns any `Reach17` sequence into
a `ReachAll` sequence of the same length. So no such `n` exists.

The cause is the carrier difference the node itself records: the legacy statement is on finite
sets, where `cleared` and `clearedRev` are one state; Omega's states are listings. The DAG
statement of OWE-41 does not carry a hypothesis on the listing of `g`. Neither the DAG nor the
Lean was changed; the fix (for example "for some listing of the same terms", or a hypothesis
that the listing of `g` is one that the changes produce) is for the lead to decide.

The Lean names cited in this paper were all checked against the source file.
