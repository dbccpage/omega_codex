# E011 - State the exact dynamics-congruence criterion

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E003](E003_projection_fiber_primitive_difference.md), [E007](E007_ambient_dynamics.md)
- **Authority effect:** `None`

## Target statement

Instantiate InvariantCongruent for φ=p∘T under fiberPD.

## Invariant

For all x,y, p x=p y implies p(Tx)=p(Ty).

## Boundary

This is the criterion for p∘T to descend; it is independent of whether T leaves the selected
section image.

## Witness

A map T that changes only the hidden coordinate.

## Falsifier

Two same-fiber points mapped to different presented values.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E011_fiber_dynamics_congruence.lean`

- lean4/shared_kernel/primitive_difference.lean:297-353

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Checking T only on the chosen section is insufficient.
