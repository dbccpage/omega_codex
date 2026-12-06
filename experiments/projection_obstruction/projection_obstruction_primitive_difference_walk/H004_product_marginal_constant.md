# H004 - Derive product-map constant two and transfer coefficient three

- **Evidence status:** `LANDED_CONDITIONAL`
- **Obligation kind:** `DERIVATION`
- **Path role:** `OPTIONAL_ENRICHMENT`
- **Dependencies:** [H003](H003_lipschitz_transfer.md)
- **Authority effect:** `None`

## Target statement

Bind every host-space assumption and either instantiate it after the quantum host import or
label the theorem abstract.

## Invariant

Under the declared tensor and partial-trace hypotheses, the product-of-marginals map is
2-Lipschitz and the residual transfer coefficient 1+L is therefore 3.

## Boundary

All cross-space tensor and quantum-information facts are imports; the theorem is conditional
bookkeeping and is instantiated only after I001.

## Witness

Instantiate the abstract inequalities on a finite declared product fixture.

## Falsifier

Unnormalized factors or a nonmultiplicative norm break the constant.

## Current evidence

- Candidate Lean (2026-08-18 night walk; not estate close): `lean4/genx/_work_review_queue/grok_pd_night_20260814/H004_product_marginal_constant.lean`

- lean4/research_programs/004_projection_obstruction/po000_l001_projection_transfer.lean:95-157

## Required deliverables and gates

- A Lean statement whose hypotheses expose every item named in the boundary.
- A positive finite fixture implementing the witness.
- A negative test or theorem implementing the falsifier.
- An axiom report and source hash bound to the checked theorem statement.
- Paper and claim-ledger wording no stronger than the checked statement.

## Nonclaims

The coefficient three is not the Lipschitz constant of the product map itself.
