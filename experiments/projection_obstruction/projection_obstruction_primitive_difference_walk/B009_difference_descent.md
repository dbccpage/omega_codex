# B009 - Characterize descent of the difference map

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Retain the iff theorem and its no-go countermodel as a mandatory fence.

## Invariant

δ descends to quotient representatives exactly when it is congruent in both arguments.

## Boundary

Representative congruence is a new hypothesis, not a consequence of zero equivalence.

## Witness

A supplied DeltaCongruent instance produces the quotient factor.

## Falsifier

The Bool all-zero/nonconstant countermodel has a valid zero equivalence and no residual
descent.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B009_difference_descent.lean`

- lean4/shared_kernel/primitive_difference.lean:67-295

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

ZeroRel equivalence alone never licenses quotient-level residual arithmetic.
