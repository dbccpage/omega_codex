# F001 - Import a finite poset and covering edges

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B012](B012_presentation_map_naturality.md)
- **Authority effect:** `None`

## Target statement

Define and validate the finite cover presentation.

## Invariant

A finite object set, partial order, and covering-edge relation satisfy the declared poset
and cover laws.

## Boundary

No graph, poset, or cover relation is forced by primitive difference.

## Witness

A three-element chain with two covering edges.

## Falsifier

An arbitrary directed cycle fails antisymmetry and cannot inhabit this interface.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F001_finite_poset_cover.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:215-223

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

The poset is a chosen presentation, not universal reality.
