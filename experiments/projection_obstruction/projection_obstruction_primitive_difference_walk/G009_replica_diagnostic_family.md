# G009 - Declare the replica diagnostic family

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [F006](F006_raw_defect_tally.md)
- **Authority effect:** `None`

## Target statement

Formalize the full data-dependent J_E type before proving representation theorems.

## Invariant

For every finite labeled subset E and data x, J_E(x) is a nonnegative declared diagnostic
with explicit local gauges.

## Boundary

The graph and primitive difference select no such functional; its domain and gauge
faithfulness are assumptions.

## Witness

A weighted sum of local absolute gauges.

## Falsifier

An ℓ² or nonlinear aggregate satisfies different axioms.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/G009_replica_family.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:369-410

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

A scalar skeleton over Finset alone is not the full paper type.
