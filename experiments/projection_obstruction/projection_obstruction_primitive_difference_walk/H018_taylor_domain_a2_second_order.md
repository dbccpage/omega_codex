# H018 - Prove the D(A²)+C2 second-order expansion

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md), [H017](H017_taylor_c1_first_order.md)
- **Authority effect:** `None`

## Target statement

Formalize the domain-aware second derivative and little-o remainder.

## Invariant

With the named generator-domain and C2 hypotheses, the residual has the paper's second-order
term plus o(t²).

## Boundary

Membership in D(A²) and differentiability of the retraction terms are explicit.

## Witness

A bounded generator supplies a simple instance.

## Falsifier

An orbit outside D(A²) blocks the second derivative formula.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H018_taylor_domain_a2_second_order.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:328-341

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The result is not a uniform O(t³) estimate.
