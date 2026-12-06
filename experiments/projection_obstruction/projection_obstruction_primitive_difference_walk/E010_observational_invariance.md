# E010 - Characterize observational invariance

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md), [E008](E008_projection_escape_residual.md)
- **Authority effect:** `None`

## Target statement

Specialize the existing quotient equality theorem to the escape endpoints.

## Invariant

classOf(T(i m))=classOf(P(T(i m))) exactly when the projection escape residual is Zero.

## Boundary

The equivalence is relative to the declared PrimitiveDifference and says nothing about
literal membership in the section image.

## Witness

Use classOf_eq_iff_zeroRel in fiberPD and in one coarser observer.

## Falsifier

A total Zero predicate makes the statement vacuously true.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E010_observational_invariance.lean`

- lean4/shared_kernel/primitive_difference.lean:60-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Observational invariance is not absolute sameness.
