# H012 - Import a C0 contraction semigroup and generator

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H005](H005_banach_manifold_host.md)
- **Authority effect:** `None`

## Target statement

Define the semigroup package and domain-aware orbit derivative interface.

## Invariant

A family T_t on X is a strongly continuous contraction semigroup with generator A and
explicit graph-domain regularity.

## Boundary

Strong continuity, contraction, time domain, and unbounded-generator domains are separate
fields.

## Witness

A bounded matrix exponential semigroup in finite dimension.

## Falsifier

An arbitrary family of endomaps failing T_{t+s}=T_tT_s is refused.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H012_c0_semigroup_generator.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-277

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

This imports continuous time rather than deriving it.
