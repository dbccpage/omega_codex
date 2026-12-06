# E021 - Prove the projection nonconflation matrix

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E017](E017_escape_with_exact_descent.md), [E018](E018_descent_failure_without_escape.md), [E019](E019_motion_without_escape.md), [E020](E020_hidden_state_semigroup_defect.md)
- **Authority effect:** `None`

## Target statement

Publish a complete proved/false/open implication matrix and use it as the endpoint
vocabulary contract.

## Invariant

Escape, literal invariance failure, observational residual, projected motion, fiber-descent
failure, and composition defect remain separately named predicates.

## Boundary

Only implications with explicit extra hypotheses appear in the final theorem matrix.

## Witness

The four finite models jointly realize the required separations.

## Falsifier

Any matrix cell claimed without a theorem or countermodel remains OPEN rather than inferred
by terminology.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E021_projection_nonconflation.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:283-361

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Projection obstruction is not one scalar until a specific observer and objective are
declared.
