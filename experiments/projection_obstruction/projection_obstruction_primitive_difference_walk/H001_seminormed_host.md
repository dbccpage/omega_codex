# H001 - Import a seminormed additive host

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [E006](E006_induced_idempotent.md)
- **Authority effect:** `None`

## Target statement

Define the host interface and separate norm from seminorm conclusions.

## Invariant

X carries a declared additive structure and separating norm or explicitly weaker seminorm
compatible with the endomap P.

## Boundary

Neither addition nor a norm is forced by the set-theoretic projection spine.

## Witness

A finite-dimensional real normed space with a linear projection.

## Falsifier

A bare finite set has no subtraction or norm expression.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H001_seminormed_host.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_projection_transfer.lean:43-72

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Metric magnitude is observer- and unit-dependent.
