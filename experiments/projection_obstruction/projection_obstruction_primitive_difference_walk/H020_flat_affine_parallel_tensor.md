# H020 - Prove the flat-affine parallel-tensor lemma

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H013](H013_c2_retraction_manifold_chart.md)
- **Authority effect:** `None`

## Target statement

Formalize the differential-geometric lemma separately from the elementary H007 affine-field
criterion.

## Invariant

On a connected torsion-free flat affine manifold, a parallel (1,1)-tensor has constant
components in an affine chart.

## Boundary

Connectedness, torsion-free flat connection, parallelness, tensor type, and affine chart are
all explicit.

## Witness

A constant matrix tensor on affine Euclidean space.

## Falsifier

Drop connectedness or parallelness to obtain nonconstant components.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H020_flat_affine_parallel_tensor.lean`

- PO-000 Lemma 3.2

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This lemma does not prove that the paper's DPi is parallel.
