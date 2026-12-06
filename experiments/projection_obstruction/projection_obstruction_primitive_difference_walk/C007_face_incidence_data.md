# C007 - Import typed face and incidence data

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C006](C006_graded_cells.md)
- **Authority effect:** `None`

## Target statement

Define face maps or signed incidence and validate source, target, and degree.

## Invariant

Every cell face is typed in the preceding degree, with an explicit orientation or incidence
coefficient.

## Boundary

A graph is only the degree-one specialization; arbitrary incidence need not form a complex.

## Witness

The oriented boundary of a triangle.

## Falsifier

A mutated incidence matrix with nonzero boundary squared.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C007_face_incidence_data.lean`

- lean4/genx/fable_primitive_difference_bridge_20260813/CellGrammar.lean:22-26

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Incidence data are not derived from the mere existence of cells.
