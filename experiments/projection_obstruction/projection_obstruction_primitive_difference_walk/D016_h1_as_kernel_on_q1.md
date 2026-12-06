# D016 - Identify H¹ with the kernel of descended d1

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D002](D002_cohomology_quotient.md), [D015](D015_d1_on_gauge_quotient.md)
- **Authority effect:** `None`

## Target statement

Formalize the equivalence and use it to align Phi on Q¹ with Gamma through dbar1.

## Invariant

H¹=Z¹/B¹ is canonically equivalent to ker(dbar1) inside Q¹.

## Boundary

The statement requires B¹⊆Z¹ and the exact quotient/subtype constructions.

## Witness

A closed nonexact cochain maps to a nonzero element of ker(dbar1).

## Falsifier

A nonclosed gauge class lies outside the kernel and is not an H¹ element.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D016_h1_as_kernel_on_q1.lean`

- standard quotient-kernel bridge; finite_cochain_complex.lean:25-201

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Nonexact and nonclosed does not mean a nonzero cohomology class.
