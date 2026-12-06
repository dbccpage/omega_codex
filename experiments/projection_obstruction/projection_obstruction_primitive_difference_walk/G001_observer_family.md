# G001 - Import a finite nonempty observer family

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F006](F006_raw_defect_tally.md)
- **Authority effect:** `None`

## Target statement

Define observer identities, scopes, and family provenance.

## Invariant

Observers are indexed, versioned maps with a finite nonempty family and declared domains.

## Boundary

Finiteness and nonemptiness are needed for maxima and finite sums; observers need not be
faithful.

## Witness

Two coordinate projections on a finite vector space.

## Falsifier

An empty family makes the advertised maxima and joint coverage undefined.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G001_observer_family.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:976-1009

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Observer agreement does not create an external truth predicate.
