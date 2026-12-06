# D002 - Construct cohomology as a quotient

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [D001](D001_cocycles_coboundaries.md)
- **Authority effect:** `None`

## Target statement

Construct the quotient rather than storing an H1 label or Boolean.

## Invariant

H^n is the quotient group or module Z^n/B^n with its universal property.

## Boundary

The quotient is formed only after proving B^n is a subgroup or submodule of Z^n.

## Witness

A filled triangle and an unfilled cycle distinguish trivial from nontrivial H¹.

## Falsifier

The same vertices and edges with different 2-cells change H¹.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D002_cohomology_quotient.lean`

- lean4/research_programs/000_witnessed_difference/000_coda_foc_l20_a_kernel.lean:43-61

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

A field named H1 is not computed cohomology.
