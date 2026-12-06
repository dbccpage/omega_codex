# E024 - Use classOf as the canonical quotient presentation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Package q as a presentation map and instantiate E003-E014 on it.

## Invariant

For q=classOf, q x=q y iff ZeroRel x y, and q is surjective onto the residual quotient.

## Boundary

This connects the existing quotient kernel to Phase E without introducing an arbitrary
external presentation p.

## Witness

The Bool collapse quotient.

## Falsifier

Replacing q by an arbitrary p without proving fiber agreement severs the connection.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E024_canonical_quotient_presentation.lean`

- lean4/shared_kernel/primitive_difference.lean:45-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The canonical quotient map still supplies no representative section.
