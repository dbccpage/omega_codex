# B003 - Introduce a raw zero or indistinguishability relation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B001](B001_raw_distinction.md)
- **Authority effect:** `None`

## Target statement

Define the pre-functional relation stratum skipped by the current PrimitiveDifference
record.

## Invariant

A relation Z : X → X → Prop records declared observational sameness together with an
exhibited pair for which Z fails.

## Boundary

No reflexivity, symmetry, transitivity, number, residual carrier, or function is present.

## Witness

Equality on Bool with the false/true nonzero pair.

## Falsifier

A directed nontransitive three-point relation shows the equivalence laws are independent
imports.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B003_raw_zero_relation.lean`

- lean4/shared_kernel/primitive_difference.lean:13-18

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This zero relation is not Fable's positive apartness relation; its polarity is fixed before
closure or quotienting.
