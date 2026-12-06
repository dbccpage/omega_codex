# E002 - Instantiate subtraction as a primitive difference

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B004](B004_functionalization_debt.md), [B005](B005_zero_law_independence.md), [D005](D005_coefficient_specialization.md)
- **Authority effect:** `None`

## Target statement

Provide a generic additive-group instance and identify its assumptions.

## Invariant

In an additive group, δ(x,y)=x-y and Zero(v) iff v=0 yields ZeroRel exactly equality.

## Boundary

The additive group is an imported enrichment and this node is not on the minimal
set-theoretic path.

## Witness

Integers under subtraction.

## Falsifier

A nonadditive carrier has no such subtraction instance.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E002_additive_primitive_difference.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:118-140

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Subtraction is not primitive difference itself.
