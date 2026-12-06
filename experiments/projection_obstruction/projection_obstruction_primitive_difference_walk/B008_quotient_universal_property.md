# B008 - Prove the residual quotient universal property

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B005](B005_zero_law_independence.md), [B006](B006_equivalence_closure.md), [B007](B007_zero_relation_exactness.md)
- **Authority effect:** `None`

## Target statement

Root the existing quotient and factorization theorems and bind their assumptions to
receipts.

## Invariant

The class map is surjective, class equality is exactly ZeroRel, and an observable factors
uniquely exactly when it is class-constant.

## Boundary

The result uses only the supplied Setoid; it selects no representative and does not make δ
descend.

## Witness

The Bool collapse quotient and a class-constant observable.

## Falsifier

The all-zero/nonconstant residual model shows the residual itself need not descend.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B008_quotient_universal_property.lean`

- lean4/shared_kernel/primitive_difference.lean:24-65,297-473

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A quotient universal property does not supply a canonical section.
