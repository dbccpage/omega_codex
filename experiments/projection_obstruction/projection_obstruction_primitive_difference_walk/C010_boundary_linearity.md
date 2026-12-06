# C010 - Extend the boundary linearly

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C007](C007_face_incidence_data.md), [C008](C008_face_identities.md), [C009](C009_chain_groups.md)
- **Authority effect:** `None`

## Target statement

Define the boundary on generators and prove its unique linear extension.

## Invariant

Incidence on generators extends uniquely to an R-linear boundary map.

## Boundary

Linearity is proved through the free-module universal property rather than stored as an
unexplained field.

## Witness

The boundary of a sum of two basis cells equals the sum of their boundaries.

## Falsifier

A nonlinear candidate agreeing only on one basis element fails the extension law.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C010_boundary_linearity.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:19-20

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Linearity does not determine the incidence coefficients.
