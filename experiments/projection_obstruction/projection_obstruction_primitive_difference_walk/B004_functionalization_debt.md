# B004 - Price functionalization of a relation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B003](B003_raw_zero_relation.md)
- **Authority effect:** `None`

## Target statement

Prove existence of a conservative realization and nonuniqueness of realizations.

## Invariant

A triple D, δ, Zero realizes R exactly when R x y ↔ Zero (δ x y) for all x and y.

## Boundary

D, δ, and Zero are representation choices, even when existence is obtained by a conservative
Prop encoding.

## Witness

Take D = Prop, δ = R, and Zero = identity.

## Falsifier

Two nonisomorphic codomains can realize the same R, refuting a canonical functionalization.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B004_functionalization.lean`

- lean4/research_programs/000_witnessed_difference/pre_functional_ground.lean:28-32
- lean4/shared_kernel/primitive_difference.lean:13-18

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Existence of a functional encoding does not make its codomain ontologically primitive.
