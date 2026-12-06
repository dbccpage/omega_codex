# H022 - Fence the Mori-Zwanzig interpretation

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H021](H021_semigroup_defect_cubic_coefficient.md)
- **Authority effect:** `None`

## Target statement

Record the bridge as OPEN or prove it with exact definitions.

## Invariant

Any identification of K_{Pi,A} with a Mori-Zwanzig memory kernel requires a separately
proved transform or representation theorem.

## Boundary

Terminological resemblance and nonsemigroup behavior are insufficient.

## Witness

A future explicit projection-operator derivation would discharge the bridge.

## Falsifier

Two systems with the same local defect coefficient but different memory kernels refute an
unqualified identity.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H022_no_mori_zwanzig_identification.lean`

- omega_research/programs/004_projection_obstruction/005_projection_memory_curvature/005_projection_memory_curvature.md

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The roadmap makes no current Mori-Zwanzig equivalence claim.
