# H010 - Build affine and chart countermodels

- **Evidence status:** `OPEN`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H007](H007_affine_chart_criterion.md), [H008](H008_curvature_to_coordinate_bridge.md)
- **Authority effect:** `None`

## Target statement

Mechanize enough finite-dimensional calculus to replay the implication matrix.

## Invariant

The countermodel suite separates nonconstant ambient terms, nonconstant coordinate Jacobian,
chart dependence, and no-global-affine-representation claims.

## Boundary

Each model lives in a declared finite-dimensional smooth host.

## Witness

Include one linear projection and one nonlinear retraction with explicit charts.

## Falsifier

Any stronger implication lacking its nondegeneracy hypothesis is broken by one fixture.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H010_affine_countermodel_suite.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction_claim_ledger.md

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Examples do not classify all smooth conjugacies.
