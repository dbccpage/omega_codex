# H005 - Import the Banach ambient host

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H001](H001_seminormed_host.md)
- **Authority effect:** `None`

## Target statement

Define the minimal ambient analytic carrier independently of the geometry and dynamics
packages.

## Invariant

X is a declared Banach space with the operations needed by later analytic nodes.

## Boundary

No semigroup, submanifold, chart, retraction, or differentiability is bundled here.

## Witness

A finite-dimensional real Banach space.

## Falsifier

A noncomplete normed host does not inhabit this exact interface.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H005_banach_manifold_host.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-260,273-277

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Banach structure is an optional import, not a primitive consequence.
