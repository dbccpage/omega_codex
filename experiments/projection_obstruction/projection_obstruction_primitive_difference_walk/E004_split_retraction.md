# E004 - Import a split presentation and section

- **Evidence status:** `OPEN`
- **Obligation kind:** `DECLARED_IMPORT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [E003](E003_projection_fiber_primitive_difference.md)
- **Authority effect:** `None`

## Target statement

Define a SplitPresentation structure and its exact law.

## Invariant

Maps p:X→M and i:M→X satisfy p(i(m))=m for every m.

## Boundary

The section is explicit; no linearity, smoothness, naturality, or selected origin is
assumed.

## Witness

p(a,b)=a and i(a)=(a,false) on Bool×Bool.

## Falsifier

Any p and i with p(i m)≠m fail the split law.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/E004_split_retraction.lean`

- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:124-129,206-210,258-265

## Required deliverables and gates

- A typed schema or Lean structure exposing every imported field and law.
- A nontrivial finite model showing that the import package is consistent.
- An independence witness or no-go result showing the package is not forced by its
  dependencies.
- Admission checks for malformed, mismatched, or provenance-free values.
- An import-ledger entry and paper wording that says declared rather than derived.

## Nonclaims

The split does not prove i∘p is the identity on X.
