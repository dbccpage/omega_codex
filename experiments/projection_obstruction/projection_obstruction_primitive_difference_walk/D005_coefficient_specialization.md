# D005 - Specialize coefficient systems explicitly

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C009](C009_chain_groups.md), [D004](D004_finite_coordinatization.md)
- **Authority effect:** `None`

## Target statement

Introduce a generic coefficient layer and record specialization-dependent theorems.

## Invariant

Generic additive results are proved first, then instantiated for integers, rationals, finite
fields, or other declared coefficients.

## Boundary

Order, absolute value, division, and topology are priced separately from the additive group.

## Witness

Integer and rational instances of one finite complex.

## Falsifier

F₂ erases sign and torsion can change H.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D005_coefficient_specialization.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:13-21

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Results over Q do not automatically hold over every coefficient system.
