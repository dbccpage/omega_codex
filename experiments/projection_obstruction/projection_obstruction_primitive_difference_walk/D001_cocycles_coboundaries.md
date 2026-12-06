# D001 - Define cocycles and coboundaries

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C011](C011_boundary_squared_zero.md), [C012](C012_cochain_dualization.md)
- **Authority effect:** `None`

## Target statement

Root the elementary consequences after replacing or clearly pricing the assumed chain
complex.

## Invariant

Z^n is the kernel of d^n, B^n is the range of d^{n-1}, and B^n is contained in Z^n.

## Boundary

The inclusion depends exactly on d squared zero and the declared additive structure.

## Witness

A triangle coboundary is closed.

## Falsifier

A mutated boundary with nonzero square yields a coboundary that is not closed.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D001_cocycles_coboundaries.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:25-115

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Closed does not imply exact.
