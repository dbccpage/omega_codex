# D011 - Prove existence or certify the Phi₁ optimum

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D010](D010_weighted_l1_gauge.md)
- **Authority effect:** `None`

## Target statement

Build a certificate checker and prove its soundness and finite completeness at the declared
boundary.

## Invariant

For each finite rational ω, either an attained optimum and certificate are produced or an
exact infimum statement records nonattainment.

## Boundary

Minimum and infimum are distinct; completeness needs a checked finite LP, rank, or
Smith-normal-form argument.

## Witness

A small rational primal-dual certificate with matching objective values.

## Falsifier

Remove finite dimension or positive weights to obtain degeneracy or possible nonattainment.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D011_phi1_existence.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:211-214,260-262
- lean4/research_programs/000_witnessed_difference/phi1_primal_dual_certificate.lean

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Uniqueness conditional on an IsPhi1 witness is not existence of that witness.
