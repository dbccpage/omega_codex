# B010 - Characterize observable descent and the LGGR witness

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B002](B002_indexed_presentation_observer.md), [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Root the factorization iff, pair decomposition, and witness theorems with exact observer
identities.

## Invariant

An observable factors through the quotient exactly when it is class-constant; a pair factors
exactly when both components do.

## Boundary

Local/global terminology is interpretation layered on explicit observables, not generated
structure.

## Witness

Two quotient-equivalent points with equal first observable and unequal second observable.

## Falsifier

Constant and swapped-observable fixtures refute automatic asymmetry between the two roles.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B010_observable_descent_lggr.lean`

- lean4/shared_kernel/primitive_difference.lean:297-738

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

An LGGR witness is observer-relative and grants no authority.
