# C011 - Prove boundary squared is zero

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C008](C008_face_identities.md), [C009](C009_chain_groups.md), [C010](C010_boundary_linearity.md)
- **Authority effect:** `None`

## Target statement

Prove the chain law from the grammar; retain the current assumed-field version only as an
imported interface.

## Invariant

For each degree, ∂_n ∘ ∂_{n+1} = 0 by paired face cancellation or the chosen grammar law.

## Boundary

No homology or cohomology is licensed before this result; the alternating-sign witness uses
integers or a coefficient ring where the stated sign cancellation is meaningful.

## Witness

The signed oriented triangle has cancelling codimension-two faces.

## Falsifier

A wrong sign or face gives an explicit nonzero boundary squared.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C011_boundary_squared_zero.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:21
- lean4/genx/fable_primitive_difference_bridge_20260813/CellGrammar.lean:29-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A field named d1_d0_eq_zero is not a derivation of the chain law.
