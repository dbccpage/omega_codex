# D014 - Split the three projection-obstruction meanings

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [B010](B010_observable_descent_lggr.md), [D002](D002_cohomology_quotient.md), [D009](D009_section_retraction_debt.md)
- **Authority effect:** `None`

## Target statement

State three named obstruction notions and a countermodel matrix before any unifying
terminology.

## Invariant

Observable descent failure, nonzero cohomology class, and absence of a natural or optimal
section are separate predicates with only licensed implications.

## Boundary

Every carrier, observer, gauge, objective, and selector assumption is visible in the theorem
signature.

## Witness

Use one LGGR witness and a separate nontrivial-H¹ complex.

## Falsifier

A constant observable, an exact complex, and an alternate selector independently erase one
predicate without erasing the others.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/D014_split_projection_obstruction_claims.lean`
- GOM_011 v0.2.0 self-contained host: `coda_university/coda_research/006_genesis_to_omega_to_mtheory/011_three_obstruction_words/lean4/ThreeObstructionWords.lean` (`GOM011.three_words_independent`). Word 2 uses a two-term/non-image surrogate; Word 3 is a plain right-section instance without naturality or an objective. Does not close this campaign row.

- lean4/shared_kernel/primitive_difference.lean:297-738
- omega_research/programs/004_projection_obstruction/000_projection_obstruction/000_projection_obstruction.md:923-958

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The shared word obstruction does not make the predicates equivalent.
