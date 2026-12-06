# E022 - Descend the ambient monoid action under fiber congruence

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E011](E011_fiber_dynamics_congruence.md), [E012](E012_unique_descended_dynamics.md), [E014](E014_descent_agreement.md), [E015](E015_ambient_monoid_action.md)
- **Authority effect:** `None`

## Target statement

Prove action descent by the factorization universal property.

## Invariant

If every T_u preserves p-fibers, the unique descended maps S_u satisfy the monoid identity
and multiplication laws.

## Boundary

The proof is discrete and uses uniqueness of factorization; continuity is absent.

## Witness

A fiber-preserving cyclic action.

## Falsifier

Remove congruence for one element and the descended map ceases to be well-defined.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E022_descend_ambient_action.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:262-265

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This theorem forces the composition defect to vanish; it cannot define the defect case.
