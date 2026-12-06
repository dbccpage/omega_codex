# F008 - Admit a repair differential

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C012](C012_cochain_dualization.md), [F007](F007_residual_to_cochain_adapter.md)
- **Authority effect:** `None`

## Target statement

Bind repair operations to exact effect vectors and prove additivity at the selected window.

## Invariant

A declared d0:C0→C1 records the verified additive effects of licensed local repairs.

## Boundary

Observation and repair maps are distinct; repair effects must be executed or independently
replayed.

## Witness

A finite matrix whose columns are measured repair effects.

## Falsifier

A purported repair with no reproducible effect vector is refused.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/F008_repair_differential.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:943-952

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

An LLM rewrite is not automatically an additive repair.
