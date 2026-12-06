# C009 - Construct chain groups from cells

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C005](C005_free_abelian_completion.md), [C006](C006_graded_cells.md), [C007](C007_face_incidence_data.md)
- **Authority effect:** `None`

## Target statement

Construct chain groups generically before specializing to integer or rational coordinates.

## Invariant

For a declared coefficient ring R, C_n is the free R-module or free abelian group on Cell n.

## Boundary

The coefficient system is ledgered explicitly and may change signs, torsion, and exactness.

## Witness

Integer chains on an oriented triangle.

## Falsifier

Passing to F₂ erases signs and can change homology.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C009_chain_groups.lean`

- lean4/research_programs/000_witnessed_difference/finite_cochain_complex.lean:13-20

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Rational coordinates are not a primitive consequence.
