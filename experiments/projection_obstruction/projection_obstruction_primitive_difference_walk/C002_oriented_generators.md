# C002 - Import oriented generators

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C001](C001_orientation_no_go.md)
- **Authority effect:** `None`

## Target statement

Define the oriented-generator presentation and prove reversal/source/target laws.

## Invariant

Generator reversal is an involution, exchanges source and target, and is retained as
signed-presentation data rather than a second independent generator.

## Boundary

A generator is not yet a graph edge until source, target, and incidence data are supplied.

## Witness

One arrow a → b and its formal reverse.

## Falsifier

An unoriented two-element subset cannot equivariantly recover the sign of its orientation.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C002_oriented_generators.lean`

- omega_research/programs/000_witnessed_difference/001_wd1_from_primitive_difference_to_cochain_systems/001_wd1_from_primitive_difference_to_cochain_systems.md:2369-2403

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Primitive difference does not select an orientation.
