# E008 - Define the projection escape residual

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B008](B008_quotient_universal_property.md), [E004](E004_split_retraction.md), [E006](E006_induced_idempotent.md), [E007](E007_ambient_dynamics.md)
- **Authority effect:** `None`

## Target statement

Define projectionEscapePD and prove the class-equality characterization.

## Invariant

At m, the residual compares T(i m) with P(T(i m)); obstruction means the declared Zero
predicate does not erase that residual.

## Boundary

Zero is observational and need not be equality; the two endpoints and presentation are
retained.

## Witness

In the Bool split, toggle the hidden coordinate after applying i.

## Falsifier

If Zero is total, every escape residual is observationally zero despite literal off-image
motion.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E008_projection_escape_residual.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:328-347,738-745

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Nonzero escape is not yet failure of dynamics to descend through p.
