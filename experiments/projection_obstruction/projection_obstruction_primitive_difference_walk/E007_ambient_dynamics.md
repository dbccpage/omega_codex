# E007 - Import ambient dynamics

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E004](E004_split_retraction.md)
- **Authority effect:** `None`

## Target statement

Define the single-step dynamics interface before any action or semigroup specialization.

## Invariant

A typed operation T:X→X is identified by implementation or mathematical provenance.

## Boundary

No time parameter, semigroup law, continuity, reversibility, or computability is assumed.

## Witness

A finite Boolean endomap.

## Falsifier

A domain/codomain mismatch or unbound callable is refused.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E007_ambient_dynamics.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:258-265

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

Naming T evolution does not derive time.
