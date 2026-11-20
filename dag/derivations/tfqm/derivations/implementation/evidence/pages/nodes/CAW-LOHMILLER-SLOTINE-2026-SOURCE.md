# CAW-LOHMILLER-SLOTINE-2026-SOURCE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `SOURCE_RECORD`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Lohmiller and Slotine (Proc. R. Soc. A 482: 20250413, 2026, doi:10.1098/rspa.2025.0413) state that the Schrodinger equation is solved exactly by summing, over the branches j of a multi-valued classical action phi_j solving the Hamilton-Jacobi equation, the waves sqrt(rho_j) exp(i phi_j / hbar), where rho_j is the classical density transported along the same flow (Lemma 3.1, Theorem 3.2); that wave collapse follows from a classical density update (Lemma 3.3); that the construction extends to Klein-Gordon, Pauli, Dirac and Maxwell equations (Section 4); and that a classical spinor detector pair reproduces the EPR correlation -n1.n2 (Example 4.1). This node records the paper as published. Review clarification: stationary eigenwaves need not have classical phase; the harmonicity criterion requires H=C=0, and the relativistic constructions remain unchecked.

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Record only. The claim nodes CAW-* state which parts hold, under what condition, and which fail.

## Source status

Audited against the full text of Proc. R. Soc. A 482: 20250413 (2026) on 2026-11-11; recorded as an external source without adopting its premises. The internal review of 2026-11-13 (dag/derivations/overclaim/reviews/2026-11-13_classical_action_paper_external_review.md) is cited by record TFQ-2622 as a reference, not as evidence for this node: it was written by the same project, so it is not independent corroboration and is not listed among the node's sources.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2622
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-LOHMILLER-SLOTINE-2026-SOURCE` `RECORD_PARENT`: [TFQ-0085](TFQ-0085.md) (OPEN)

Outgoing (8):

- `CAW-R-BORN-RULE-RETAINED` `CONDITIONAL_ON_IMPORT`: [CAW-BORN-RULE-RETAINED](CAW-BORN-RULE-RETAINED.md) (IMPORTED_ASSUMPTION)
- `CAW-R-COLLAPSE-AS-DENSITY-UPDATE` `CONDITIONAL_ON_IMPORT`: [CAW-COLLAPSE-AS-DENSITY-UPDATE](CAW-COLLAPSE-AS-DENSITY-UPDATE.md) (IMPORTED_ASSUMPTION)
- `CAW-R-LEAST-ACTION-ADMISSION-LEDGER` `GAP_NO_DERIVATION`: [CAW-LEAST-ACTION-ADMISSION-LEDGER](CAW-LEAST-ACTION-ADMISSION-LEDGER.md) (OPEN)
- `CAW-R-QUANTIZATION-AND-COULOMB` `GAP_NO_DERIVATION`: [CAW-QUANTIZATION-AND-COULOMB](CAW-QUANTIZATION-AND-COULOMB.md) (OPEN)
- `CAW-R-RESIDUAL-ENGINE-RUST` `COMPUTED`: [CAW-RESIDUAL-ENGINE-RUST](CAW-RESIDUAL-ENGINE-RUST.md) (COMPUTATIONALLY_CHECKED)
- `CAW-R-SCHRODINGER-RESIDUAL-IDENTITY` `DERIVED_LEAN`: [CAW-SCHRODINGER-RESIDUAL-IDENTITY](CAW-SCHRODINGER-RESIDUAL-IDENTITY.md) (PROVED_LEAN)
- `CAW-R-SOURCE-EXCHANGE-2026` `RECORD_PARENT`: [CAW-SOURCE-EXCHANGE-2026](CAW-SOURCE-EXCHANGE-2026.md) (SOURCE_RECORD)
- `CAW-R-STEP-BARRIER-MATCHING` `COMPUTED`: [CAW-STEP-BARRIER-MATCHING](CAW-STEP-BARRIER-MATCHING.md) (REFUTED)
