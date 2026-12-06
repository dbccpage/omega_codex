# D004 - Coordinate a finite complex

- **Evidence status:** `PARTIAL_SKELETON`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C009](C009_chain_groups.md), [C012](C012_cochain_dualization.md)
- **Authority effect:** `None`

## Target statement

Prove basis-renaming invariance and separate abstract complexes from coordinate
implementations.

## Invariant

A chosen finite basis represents chains, cochains, and differentials by finite coordinate
functions or matrices, with relabeling laws.

## Boundary

Basis, order, Nat dimensions, and enumeration are noncanonical execution cuts.

## Witness

An explicit enumeration of the triangle cells.

## Falsifier

Permuting the basis must transport matrices without changing invariant conclusions.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D004_finite_coordinatization.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:13-21,218-246

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Coordinates are a presentation, not the underlying invariant.
