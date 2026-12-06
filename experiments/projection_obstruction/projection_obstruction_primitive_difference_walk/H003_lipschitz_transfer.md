# H003 - Prove the reverse-triangle transfer bound

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H002](H002_metric_projection_residual.md)
- **Authority effect:** `None`

## Target statement

Root the theorem and state its independence from projection idempotence.

## Invariant

If P is L-Lipschitz and rho is within epsilon of sigma, then C_P(rho) is at least
C_P(sigma)-(1+L)epsilon.

## Boundary

P need not be idempotent for this metric inequality; L and epsilon are nonnegative with
exact domains.

## Witness

The existing reverse-triangle proof in a normed additive group.

## Falsifier

Remove the Lipschitz bound and choose an expansive P.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H003_lipschitz_transfer.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_projection_transfer.lean:58-87

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The inequality does not identify an optimal projection.
