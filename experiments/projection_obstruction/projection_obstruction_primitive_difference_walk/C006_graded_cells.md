# C006 - Import degree-indexed cells

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C002](C002_oriented_generators.md), [C003](C003_free_path_category.md)
- **Authority effect:** `None`

## Target statement

Define a finite cell presentation with stable identities and explicit degree.

## Invariant

A family Cell n identifies cells by explicit degree and presentation identity.

## Boundary

Dimension and grading are not implied by primitive difference.

## Witness

A toy carrier with vertices, edges, and one 2-cell.

## Falsifier

The same 1-skeleton with and without the filling 2-cell has different higher structure.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C006_graded_cells.lean`

- omega_research/programs/000_witnessed_difference/001_wd1_from_primitive_difference_to_cochain_systems/001_wd1_from_primitive_difference_to_cochain_systems.md:2369-2428,2739-2784

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

A graph does not determine its higher cells.
