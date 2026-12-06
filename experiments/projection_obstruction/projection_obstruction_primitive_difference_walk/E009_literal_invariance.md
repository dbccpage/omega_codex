# E009 - Characterize literal invariance of the chosen section

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E004](E004_split_retraction.md), [E006](E006_induced_idempotent.md), [E007](E007_ambient_dynamics.md)
- **Authority effect:** `None`

## Target statement

Prove the equality-level iff and provide the coarse-observer countermodel.

## Invariant

T(i m) lies in the image of i exactly when T(i m)=P(T(i m)).

## Boundary

This is equality-level invariance; coarse ZeroRel cannot replace equality in the statement.

## Witness

T(i m)=i(m') for an explicit m'.

## Falsifier

A coarse zero relation can erase an off-image point and make observational invariance hold
while literal invariance fails.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E009_literal_invariance.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:283-289

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Literal invariance is stronger than observational zero residual.
