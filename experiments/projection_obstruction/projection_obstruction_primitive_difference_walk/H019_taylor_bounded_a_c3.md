# H019 - Prove the bounded-generator C3 cubic remainder

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H012](H012_c0_semigroup_generator.md), [H013](H013_c2_retraction_manifold_chart.md), [H018](H018_taylor_domain_a2_second_order.md)
- **Authority effect:** `None`

## Target statement

Prove the quantitative cubic remainder theorem.

## Invariant

For bounded A and C3 retraction data, the finite-time residual expansion has the declared
O(t³) remainder on a stated neighborhood.

## Boundary

The bound includes an explicit constant and interval; boundedness cannot be replaced by an
unproved domain assertion.

## Witness

A finite matrix exponential with smooth polynomial retraction.

## Falsifier

An unbounded generator without uniform third derivative control invalidates the remainder.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H019_taylor_bounded_a_c3.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:328-341

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A local O(t³) bound is not global-in-time control.
