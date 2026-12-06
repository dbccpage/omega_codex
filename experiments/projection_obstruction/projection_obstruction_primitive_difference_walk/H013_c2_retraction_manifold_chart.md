# H013 - Import the C2 retraction, manifold, and chart package

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H005](H005_banach_manifold_host.md)
- **Authority effect:** `None`

## Target statement

Define the geometric package independently of the semigroup package.

## Invariant

M is a declared C2 submanifold of X with C2 retraction Pi and a named affine or smooth chart
where used.

## Boundary

Retraction, submanifold regularity, chart regularity, and connectedness are separate
hypotheses.

## Witness

A smooth linear subspace with its linear projection and standard chart.

## Falsifier

A nonsmooth nearest-point rule at a corner fails the C2 interface.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H013_c2_retraction_manifold_chart.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-320

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

The finite quantum product-state set need not be a smooth manifold at rank boundaries.
