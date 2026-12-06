# D003 - Instantiate primitive difference from a cochain complex

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C012](C012_cochain_dualization.md), [D001](D001_cocycles_coboundaries.md)
- **Authority effect:** `None`

## Target statement

Root and generalize the existing one-way instance with an explicit coefficient boundary.

## Invariant

On C¹, δ(x,y)=x-y and Zero(v) means v lies in im d0; the resulting ZeroRel is gauge
equivalence.

## Boundary

Subtraction, image d0, and subgroup laws are imported through the cochain complex; the
implication runs from cochains to PrimitiveDifference.

## Witness

The finite rational complex in the current kernel.

## Falsifier

A nonadditive carrier cannot instantiate subtraction or image-coset zero.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D003_cochain_to_primitive_difference.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:118-140

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

This theorem does not derive a cochain complex from primitive difference.
