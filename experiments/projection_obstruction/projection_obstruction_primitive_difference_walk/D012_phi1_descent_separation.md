# D012 - Prove Phi₁ descent and exactness separation

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D010](D010_weighted_l1_gauge.md)
- **Authority effect:** `None`

## Target statement

Retain the existing conditional proofs and connect them to the total certificate boundary.

## Invariant

Phi₁ is invariant under B¹ translation and equals zero exactly on exact cochains under
positive separating weights.

## Boundary

No total Phi function is advertised until existence or certificate coverage is established.

## Witness

Translate one cochain by d0 α and replay equal optimum values.

## Falsifier

A zero weight lets a nonexact coordinate have zero cost.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D012_phi1_descent_separation.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:290-366

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Zero objective outside the stated positive-weight domain is not exactness.
