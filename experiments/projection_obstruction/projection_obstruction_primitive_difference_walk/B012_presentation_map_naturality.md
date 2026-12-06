# B012 - Prove naturality for relation-preserving presentation maps

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [B007](B007_zero_relation_exactness.md), [B008](B008_quotient_universal_property.md)
- **Authority effect:** `None`

## Target statement

Package morphisms and prove the quotient-map identity and composition laws.

## Invariant

A relation-preserving map induces a quotient map, and the induced maps obey identity and
composition.

## Boundary

No category or functor language is used until preservation, identity, and composition are
proved.

## Witness

A finite preserving map between two supplied presentations.

## Falsifier

A nonpreserving map refuses; equal carrier cardinality does not imply compatible relations.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/B012_presentation_map_naturality.lean`

- lean4/shared_kernel/primitive_difference.lean:145-263

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A quotient map does not establish equivalence or a reversible change of presentation.
