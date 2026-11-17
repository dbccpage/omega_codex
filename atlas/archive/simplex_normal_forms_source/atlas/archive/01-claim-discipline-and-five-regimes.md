---
series: Simplex Normal Forms Archive
date: 2026-11-15
authority_effect: None
certified_implies_authorized: false
---

# Claim discipline and the five regimes

## Abstract

The simplex normal-forms corpus gathers classical relational normal forms and a larger set of extended form contracts under one YAML schema, `smplx.nf.contract.v0`. The wiki home page organizes that set into five regimes: data at rest, data in motion, data in representation, data under observation, and a cochain, topological, and physical substrate. This paper states the four-pillar test the corpus uses, the claim-hygiene quadrant it repeats, and the boundary between a declared contract and an executed check.

## 1. What a page in this corpus is

`wiki/Home.md` counts 112 canonical contracts, each with a wiki treatise and an SVG. Each treatise follows a fixed shape: identity, a four-pillar table, a worked transition, terminal routes, and non-claims. The matching YAML lives under `normal_forms/`. `normal_forms/README.md` separates two grades inside that schema. A true normal form is one whose quadrilateral says `qualifies_as_true_normal_form: true` and whose reconstruction is a relational project-join fact. An extended form contract may still exclude an anomaly, name an invariant, and route a terminal, while reconstructing by a repair stream, a compilation pass, or a boundary map rather than by a natural join.

`wiki/Theory-and-Cochain-Substrate.md` writes the four pillars as anomaly exclusion, a lossless reconstruction theorem, a dependency-preservation analysis, and syntactic decidability from the declared schema rather than from one accidental table body. The reconstruction theorems it names are Heath (1971) for a binary split under a functional dependency, Fagin (1977) for a binary split under a multivalued dependency, and Rissanen (1977) for an n-ary join dependency. For discrete cochains it writes the Hodge-style split `c = d0 p + h + d1* q` over the rationals. Where a constraint family is not decidable from the heading, the same page says the evaluator should emit `BudgetUnknown` or `Unsupported` rather than guess. Domain-key normal form and quantifier-alternation normal form are the examples it gives.

## 2. The five regimes

The home page's regime table is a reading guide, not a second copy of `identity.family`.

Data at rest asks whether a stored schema eliminates a named redundancy and reconstructs losslessly. The page lists the classical chain from `nf.classical.0nf` through `nf.classical.dknf`, including BCNF, EKNF, ETNF, RFNF, SKNF, and the nested form `nf.classical.nf2`.

Data in motion asks whether an insert, update, or delete is an exact local coboundary. The page lists `nf.change.bqnf`, `nf.coda.gbqnf`, the fermion-sign instance, the rational quotient, sign switching, and `nf.evidence.cdc`. The theory page writes the quotient `Q^1 = C^1 / im(d^0)` and four routes: Preserve when the defect is zero, Repair when the defect is a coboundary, Recompute or Invalidate when the class is a closed residual, and Invalidate or ClosureFailure when the coboundary of the defect is nonzero or the before-image is missing.

Data in representation asks whether an update commutes with a change of representation up to a sealed loss. The transport law on the theory page is `D_target ∘ F = F-bar ∘ D_source ⊕ Loss(F)`. A dropped field without a loss-ledger entry routes to `LossLedgerMissing`. A transport certificate does not authorize the target (`AuthorityLaundering` routes to Refuse). The home page's name for this transport contract is `nf.coda.mur_transport`. The same page records that an older spelling of that name was retired.

Data under observation asks whether a claim is fresh, chained to a provenance, and distinguishable for a named observer. The home page lists authority, freshness, observer, `nf.coda.eqnf`, `nf.epistemic.odnf`, `nf.epistemic.nar_nf`, and `nf.ddc.terminal_partition`.

The substrate regime asks for `∂² = 0`, an orthogonal Hodge decomposition, a rational duality gap of zero, and Bianchi or Regge closure. The page points at topological simplex normal form, discrete Hodge normal form, the Hodge canonical form, zero-float rational form, the dual witness, and the Regge, Schläfli, Lorentzian CDT, Wheeler-DeWitt, and Page-Wootters contracts.

## 3. The hygiene quadrant

The home page ends with the same four-line quadrant that individual contracts repeat. It supports machine-checkable schema validation, cochain defect classification, and terminal routing across the contract set. It does not grant operational authority and does not certify an environment the model does not contain. The narrow claim is that each contract conforms to `standard.yaml`, maps local routes to canonical terminals, and keeps `certified_implies_authorized: false`. The next test it asks for is cross-contract composition along a relational-to-cochain pipeline.

`normal_forms/README.md` repeats the quadrant for the Symbol Game subset (proposal fidelity, epistemic quotient, generalized boundary quotient, compilation, token-bounded form, epistemic fibration, certificate, loss ledger, quantifier alternation, and the quantum-classical experiment). That file's front matter sets `Lean: false` among its evidence grades and dates `last_verified` at 2026-09-29. Its canonical-source pointer leaves this repository.

## 4. How to read a status field

`identity.status` is active, draft, or, for `nf.cohomology.acnf`, deprecated. `theory_status` is established, proposed, experimental, or admitted. `verification_status` is either `executable` or `absent`, except on `nf.compilation.cpnf` and `nf.operational.schema-totality`, where `theory_status` and `verification_status` are both absent from the identity block. `docs/PROJECT_STATUS.md` warns that these are declarations. A wiki diagram is not a receipt. Regex checks on claim words do not establish mathematical correctness. The full register is paper 09.

## Sources

`wiki/Home.md`. `wiki/Theory-and-Cochain-Substrate.md`. `wiki/Project-Status.md`. `normal_forms/README.md`. `normal_forms/_golden_nfs/standard.yaml`. `docs/PROJECT_STATUS.md`.
