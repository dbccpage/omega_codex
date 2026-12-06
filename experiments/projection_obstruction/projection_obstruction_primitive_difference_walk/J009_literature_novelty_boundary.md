# J009 - Separate standard mathematics from novel system claims

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [J008](J008_paper_branch_rewrite.md)
- **Authority effect:** `None`

## Target statement

Perform a primary-source literature audit and add exact citations and novelty claims.

## Invariant

Each result is compared against quotient universal properties, descent of maps, retracts,
chain complexes, obstruction theory, and model reduction literature.

## Boundary

Novelty is claimed only for a precise theorem, synthesis, algorithm, or verified engineering
boundary not already standard.

## Witness

A literature table identifies the standard trunk and any new finite countermodel
organization or solver protocol.

## Falsifier

Finding an existing equivalent theorem requires renaming the contribution rather than
defending priority by vocabulary.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/J009_literature_novelty.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Independent rediscovery and useful synthesis can matter without being a new theorem.
