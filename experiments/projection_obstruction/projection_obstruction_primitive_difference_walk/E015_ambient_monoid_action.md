# E015 - Import an ambient discrete monoid action

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E007](E007_ambient_dynamics.md)
- **Authority effect:** `None`

## Target statement

Define the ambient action before asking whether it descends.

## Invariant

The family T satisfies T_e=id and T_uv=T_u∘T_v on X.

## Boundary

This imports a discrete action only; projection compatibility, continuity, and a generator
remain separate obligations.

## Witness

A finite cyclic action on Bool × Bool.

## Falsifier

A family failing either identity or multiplication is refused as an action.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E015_ambient_monoid_action.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:262-265

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

An ambient action need not induce an action after selected projection.
