# C012 - Dualize chains to cochains

- **Evidence status:** `OPEN`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [C009](C009_chain_groups.md), [C010](C010_boundary_linearity.md), [C011](C011_boundary_squared_zero.md)
- **Authority effect:** `None`

## Target statement

Construct the dual maps from the chain complex instead of postulating both differentials.

## Invariant

C^n = Hom(C_n,R), d^n φ = φ ∘ ∂_{n+1}, and d^{n+1}d^n = 0 follows from boundary squared
zero.

## Boundary

The coefficient target and additive-Hom structure are explicit; nonabelian targets require a
different construction.

## Witness

Integer-valued cochains on the triangle.

## Falsifier

A nonabelian target blocks the additive cochain group used here.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/C012_cochain_dualization.lean`

- lean4/genx/fable_primitive_difference_bridge_20260813/CochainWindow.lean:19-44
- lean4/genx/fable_primitive_difference_bridge_20260813/CellGrammar.lean:29-89

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

Primitive difference alone does not generate cochains.
