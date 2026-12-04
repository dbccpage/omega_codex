# FQ-PRIMDIFF-QUOTIENT-KERNEL

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `PROVED_LEAN`. Evidence grade: **E4**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For a supplied difference delta : A x A -\> B with a supplied Zero predicate that is reflexive, symmetric and transitive on delta values, ZeroRel is an equivalence and the quotient ResidualQuotient exists; a finite presented carrier X -\> Q has same-report iff equal reports (sameReport_iff). The Zero predicate and the report map are inputs.

## Grade

Evidence grade **E4** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: none: all E4 conditions hold

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Zero predicate on difference values (assumption)
- finite report map X -\> Q (assumption)

## Bottleneck

Content is the quotient construction only; nothing here yields a field, norm or Hilbert structure.

## Source status

LEAN PROVED (RECEIPTED) per ledger; Lean header for the H000..H018 family says Candidate only

## Review

- PFP review: [dag/derivations/evidence/results/FQ-PRIMDIFF-QUOTIENT-KERNEL/reviews/20261019_structure_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-PRIMDIFF-QUOTIENT-KERNEL/reviews/20261019_structure_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: The supplied ZeroRel is an equivalence and class equality iff ZeroRel is rechecked generally; finite report partitions and their full equality kernels are recomputed on the retained inputs.
  - does not support: Zero, difference laws and report map remain inputs. A quotient construction alone supplies no coefficient field, norm, Hilbert structure or preferred physical readout.
  - next test: Zero, difference laws and report map remain inputs. A quotient construction alone supplies no coefficient field, norm, Hilbert structure or preferred physical readout.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/FinitePresentedCarrier.lean`

- file: [lean4/FinitePresentedCarrier.lean](../../../../../../lean4/FinitePresentedCarrier.lean)
- sha256 (`bytes`): `46dfe8222b1ac7917a4176730bfbf73908bf4a26a99e7c19b613a48f78ced9c6`
- cited in: node.lean, record TFQ-1007
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `FinitePresentedCarrier`): recorded sha256 `46dfe8222b1ac7917a4176730bfbf73908bf4a26a99e7c19b613a48f78ced9c6` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build FinitePresentedCarrier`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `presented_carrier_separates` | yes | yes | yes | none | `#print axioms presented_carrier_separates` |
| `sameReport_iff` | yes | yes | yes | none | `#print axioms sameReport_iff` |

- counts toward the grade: yes

### Lean: `fm/lean/PrimitiveDifference.lean`

- file: [fm/lean/PrimitiveDifference.lean](../../../../../../lean4/PrimitiveDifference.lean)
- sha256 (`bytes`): `f59243d870e042b6c44b46de65f54cca9f78edad19cb527e333a76b32cdc6dc4`
- cited in: node.lean, record TFQ-1007
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `PrimitiveDifference`): recorded sha256 `f59243d870e042b6c44b46de65f54cca9f78edad19cb527e333a76b32cdc6dc4` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build PrimitiveDifference`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `zeroRel_equivalence` | yes | yes | yes | none | `#print axioms zeroRel_equivalence` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1007

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche5_full_dag_177_node_coverage_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/domain/primitive_difference.rs`

- file: [code/rust/src/qm/domain/primitive_difference.rs](../../../../../../code/rust/src/qm/domain/primitive_difference.rs)
- sha256 (`bytes`): `565be7ff89279e7f71af04e998dff76ffa055fa41f19be4f962d92db4f0815df`
- cited in: node.rust, record TFQ-1007

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `PrimitiveDifference` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/finite_frame_and_quotient.rs`

- file: [code/rust/tests/finite_frame_and_quotient.rs](../../../../../../code/rust/tests/finite_frame_and_quotient.rs)
- sha256 (`bytes`): `2f3207a10d79a866baee92bb22ed4c7c4377d13d3546bdba4b6dca987836c1d6`
- cited in: node.rust, record TFQ-1007
- check: `cd code/rust && cargo test -p theory_of_finite_qm --test finite_frame_and_quotient report_quotient_classes_are_the_distinct_reports`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `report_quotient_classes_are_the_distinct_reports` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm --test finite_frame_and_quotient report_quotient_classes_are_the_distinct_reports` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md`

- file: [atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md](../../../../../../atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md)
- sha256 (`lf-normalised`): `85ca7b22b1c1e360a4c17ad8a9e0bddae03433592585b01d23a74cd09c82929e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics_claim_ledger.md`

- file: [atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics_claim_ledger.md](../../../../../../atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics_claim_ledger.md)
- sha256 (`lf-normalised`): `0ec068458cb98411a43fd5ca8f50797bfcf3563185b7a1fbe8348b1a9616fa44`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1007_fq_primdiff_quotient_kernel.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1007_fq_primdiff_quotient_kernel.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1007_fq_primdiff_quotient_kernel.md)
- sha256 (`lf-normalised`): `81c2964b16d86deebd040e234c1478bd786dc1c8de04dc0cf2ea2cb8a1f952f8`
- generated view: listed, not counted
- cited in: record TFQ-1007
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`

## Routes

Incoming (1):

- `X-R-ROOT-TO-PRIMDIFF-KERNEL` `CONDITIONAL_ON_IMPORT`: [PG-ROOT-DIFF-STRUCTURE](PG-ROOT-DIFF-STRUCTURE.md) (ADMITTED_PRIMITIVE)

Outgoing (6):

- `FQ-R-CONTEXTUALITY` `DERIVED_LEAN`: [FQ-CONTEXTUALITY-CECH-F2](FQ-CONTEXTUALITY-CECH-F2.md) (PROVED_LEAN)
- `FQ-R-GAP-PRIM-TO-INTERFACE` `GAP_NO_DERIVATION`: [FQ-DECLARED-QUANTUM-INTERFACE](FQ-DECLARED-QUANTUM-INTERFACE.md) (IMPORTED_ASSUMPTION)
- `FQ-R-GAP-PRIM-TO-SELECTION` `CONDITIONAL_ON_IMPORT`: [FQ-PRIM-TO-QM-SELECTION-OPEN](FQ-PRIM-TO-QM-SELECTION-OPEN.md) (CONDITIONAL)
- `FQ-R-PHASE-FIBER` `CONDITIONAL_ON_IMPORT`: [FQ-PHASE-FIBER-QUOTIENT](FQ-PHASE-FIBER-QUOTIENT.md) (PROVED_LEAN)
- `FQ-R-REALIFICATION` `DERIVED_LEAN`: [FQ-IMPL-REALIFICATION-ADAPTER](FQ-IMPL-REALIFICATION-ADAPTER.md) (PROVED_LEAN)
- `FQ-R-TRACE-ZERO-DUAL` `COMPUTED`: [FQ-TRACE-ZERO-DUALITY-K23](FQ-TRACE-ZERO-DUALITY-K23.md) (COMPUTATIONALLY_CHECKED)
