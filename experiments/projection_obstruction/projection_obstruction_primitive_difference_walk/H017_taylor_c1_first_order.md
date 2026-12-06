# H017 - Prove the C1 first-order residual expansion

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Formalize the first-order Banach-space expansion.

## Invariant

Under the paper's C1 orbit and retraction hypotheses, the residual is t times its first
derivative plus o(t).

## Boundary

Only the first-order little-o conclusion is claimed.

## Witness

A bounded finite-dimensional C1 curve.

## Falsifier

A nondifferentiable orbit has no licensed first-order expansion.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H017_taylor_c1_first_order.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:328-341

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

No quadratic bound follows from C1 alone.
