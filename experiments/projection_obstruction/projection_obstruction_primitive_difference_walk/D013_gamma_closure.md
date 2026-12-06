# D013 - Prove the closure diagnostic

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C011](C011_boundary_squared_zero.md), [C012](C012_cochain_dualization.md), [D001](D001_cocycles_coboundaries.md)
- **Authority effect:** `None`

## Target statement

Generalize the proof boundary and add the seminorm falsifier.

## Invariant

Gamma(ω)=norm(d1ω) is gauge-invariant because d1d0=0 and vanishes exactly on closed cochains
for a separating norm.

## Boundary

The norm and its separation property are explicit; a seminorm requires a weaker conclusion.

## Witness

The current finite gammaRaw and gammaL1 calculations.

## Falsifier

A seminorm with nontrivial kernel gives Gamma zero on a nonclosed cochain.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D013_gamma_closure.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:142-201,379-397

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Gamma zero does not imply exactness.
