# C008 - Derive face identities from the chosen grammar

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C007](C007_face_incidence_data.md)
- **Authority effect:** `None`

## Target statement

Replace stored boundarySquare claims with syntax-level face proofs where possible.

## Invariant

The selected simplicial, cubical, or other grammar proves its required face identities.

## Boundary

The grammar family is named; incompatible cell grammars are not collapsed into one syntax.

## Witness

The two orders of deleting vertices from a 2-simplex pair as required.

## Falsifier

Mutating one face map breaks an identity and must be detected.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C008_face_identities.lean`

- lean4/genx/fable_primitive_difference_bridge_20260813/CellGrammar.lean:22-65

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

One grammar's identities do not establish uniqueness of that grammar.
