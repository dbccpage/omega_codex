---
id: "OWE-38"
code: "SPLIT-NUMBER-CLIQUE-SIZE-LOWER-BOUND"
title: "Clique-Size Lower Bound on the Split Number of a State of the Carrying-Map Change System"
stage: "08_succession"
spine_rung: 3
status: "OWED"
status_detail: "DISCHARGED_PROOF_OBLIGATION"
dag_layer: "6_OWED_BRIDGES"
parents:
  - "DER-147"
children: []
ledger_rows:
  - "N04"
  - "N08"
claim_hygiene: "STRICT_COMPLIANT"
---

# OWE-38: Clique-Size Lower Bound on the Split Number of a State of the Carrying-Map Change System

**Checked result at DER-16103.** On the carrying-map state every list of distinct mutually joined terms needs at least its length in colours. Thus the bound holds for every least split. The pentagon has maximum clique size two and least split three. [Derivation report](../08_spine/ready_obligations_2026_11_20.md)

The original obligation and its earlier evidence follow.

## §1. What Is Owed

**Claim label: OWED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting: the state carrier of `WitnessedDifference.CarryingMapObstruction` (DER-147), with

    Split s k      := exists c : Nat -> Fin k, forall p in s.A, c p.1 != c p.2
    LeastSplit s k := Split s k and forall j, Split s j -> k <= j.

Owed: for a state `s` and a list of `m` distinct terms such that every two of them are joined by
an asserted pair of `s` (in either order), every `k` with `Split s k` satisfies `m <= k`. Hence
`LeastSplit s k` gives `m <= k`.

Lower bound, stated in full. Task: colour the terms of `s` so that no asserted pair lies inside
one class. Comparison class: colourings `c : Nat -> Fin k`. Cost measure: the number of classes
`k`. Bound: `k >= m` for every clique of size `m`.

In plain English: `m` mutually related terms need `m` different classes.

## §2. Why It Is Owed

DER-147 carries how the split number moves along changes (it does not decrease without removal)
and two computed values, and stops there. The module's own OPEN line names the clique bound. It is
the first general lower bound one would want next to the monotonicity statement, and without it
the only lower bounds available are the two fixtures.

The node records that this is not a legacy open cell: the source (`paper/second/paper.md` D13)
states monotonicity only and no clique statement was found there. It is owed by this repository's
own module.

Admission while open (`split_colouring_domain_terms`): the colouring is of all of `Nat` and
only endpoints of asserted pairs are tested, as in the module.

## §3. Partial Results Already Carried

In `fm/lean/WitnessedDifference/CarryingMapObstruction.lean` (DER-147):

- monotonicity: `split_mono`, `least_split_mono`;
- the trivial floor: `split_zero_false` (no colouring into zero classes; this needs no assertion,
  since `Nat -> Fin 0` is empty);
- fixtures: `fixture_split_rises`, `fixture_removal_lowers_split`;
- two least values: `least_split_path` (2) and `least_split_tri` (3). The triangle is a clique of
  size 3, so `least_split_tri` is the owed bound at `m = 3`, attained.

No matching upper bound is stated either.

## §4. What Would Discharge It

A core-only Lean theorem of the stated bound, for example by pigeonhole on the colouring
restricted to the clique: `m` distinct terms into fewer than `m` classes puts two in one class,
and those two are joined by an asserted pair. A core pigeonhole is already in the repository
(`pigeonhole_inj_le` in DER-26's module is used that way by DER-184).

The node also asks for a fixture where the bound is strict (a state whose least split number
exceeds its largest clique); the attained case is already `least_split_tri`.

## §5. Admission and Neighbours

Admissions named by the DAG node: `split_colouring_domain_terms`.

Admission defined by this node: `split_colouring_domain_terms`.

Edges:

- from `DER-147` (motivates_bridge): The split number is carried through its monotonicity and fixtures and its clique-size lower bound is listed as open.

No Lean file, module or receipt is attached to this node. Node doc reference: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`.

## §6. Source Provenance

Recorded in the node: the OPEN line of the `CarryingMapObstruction` module; H3V7N5QF@e38945d
`paper/second/paper.md` D13; `WAVE3_REPORT.md` section 8 (CarryingMapObstruction).

## §7. What Is Not Claimed

- The bound is not claimed, although its proof sketch is short. Until a Lean theorem exists it is
  owed.
- No upper bound and no formula for the split number is claimed.
- The split number is not identified with a chromatic number of a graph by any Lean statement.

## §8. Discrepancies

None found: every Lean name this paper cites as carried was checked against the named source file, and the items the node lists as not carried were checked to be absent.
