# G015 - Check finite rational primal-dual certificates

- **Evidence status:** `PARTIAL_SKELETON`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D010](D010_weighted_l1_gauge.md)
- **Authority effect:** `None`

## Target statement

Root the checker and connect certificate soundness to Phi existence on covered instances.

## Invariant

A primal repair and dual separator with matching values certify the finite weighted ℓ¹
optimum.

## Boundary

The certificate checker uses exact rationals and binds the matrix, weights, and residual.

## Witness

The existing two-edge exact certificate.

## Falsifier

Perturb one dual inequality or objective equality and the checker refuses.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G015_primal_dual_certificate.lean`

- lean4/research_programs/000_witnessed_difference/phi1_primal_dual_certificate.lean

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A successful certificate on one instance is not completeness of the solver.
