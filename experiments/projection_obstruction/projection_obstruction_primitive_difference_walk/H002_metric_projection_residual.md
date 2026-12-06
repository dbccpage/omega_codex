# H002 - Define the metric projection residual

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [E006](E006_induced_idempotent.md), [H001](H001_seminormed_host.md)
- **Authority effect:** `None`

## Target statement

Formalize norm and seminorm versions separately.

## Invariant

C_P(x)=norm(x-Px) is nonnegative and vanishes exactly at fixed points when the norm
separates points.

## Boundary

For a seminorm, zero means membership in its kernel rather than equality.

## Witness

Euclidean projection onto one coordinate axis.

## Falsifier

A seminorm ignoring the hidden coordinate makes an off-fixed point cost zero.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H002_metric_projection_residual.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_projection_transfer.lean:43-72

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

C_P is not the same as fiber-descent failure.
