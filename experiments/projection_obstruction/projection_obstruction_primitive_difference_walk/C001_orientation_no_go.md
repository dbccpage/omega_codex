# C001 - Prove the orientation no-go under relabeling symmetry

- **Evidence status:** `LANDED_COUNTERMODEL`
- **Obligation kind:** `COUNTERMODEL`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B001](B001_raw_distinction.md)
- **Authority effect:** `None`

## Target statement

Root the finite no-go and state its exact group-action hypotheses.

## Invariant

A fully relabeling-equivariant rule cannot canonically orient an otherwise symmetric
two-point carrier.

## Boundary

Orientation is either a priced import or the result of an explicit symmetry-breaking
witness.

## Witness

The transposition of a two-point set acts without a fixed orientation.

## Falsifier

Any allegedly canonical orientation must be reversed by the swap while remaining unchanged
by equivariance.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C001_orientation_no_go.lean`

- lean4/research_programs/000_witnessed_difference/000_wd000_finite_equality_no_go.lean:32-104

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The theorem does not prohibit supplied or context-relative orientation.
