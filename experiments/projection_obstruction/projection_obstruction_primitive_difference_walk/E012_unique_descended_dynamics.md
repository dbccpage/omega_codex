# E012 - Prove unique descended dynamics iff fiber congruence

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E005](E005_fiber_quotient_equivalence.md), [E011](E011_fiber_dynamics_congruence.md)
- **Authority effect:** `None`

## Target statement

Transport the invariant-factor theorem across the quotient equivalence and repair the PO-016
image/surjectivity gap.

## Invariant

There exists a unique Tbar:M→M with Tbar∘p=p∘T exactly when T preserves p-fibers.

## Boundary

Uniqueness on all M uses surjectivity supplied by the section; without it uniqueness holds
only on im p.

## Witness

Define Tbar(m)=p(T(i m)) when congruence holds.

## Falsifier

A nonsurjective p permits distinct extensions away from im p, refuting global uniqueness.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E012_unique_descended_dynamics.lean`

- lean4/shared_kernel/primitive_difference.lean:329-361
- omega_research/programs/004_projection_obstruction/016_primitive_projection_descent_law/016_primitive_projection_descent_law.md:48-58

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

An existential factor through im p is not a unique total factor on an arbitrary codomain.
