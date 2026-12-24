# DS-CPTP-COMPLETE-POSITIVITY-IMPORT

Stage: [FINITE_QM_STRUCTURE](../stages/FINITE_QM_STRUCTURE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Complete positivity (K tensor I \>= 0), Kraus/Choi/Stinespring forms and coherence transport above the classical kernel are imported; a positive map that is not completely positive shares the identity kernel (Rust test). Stinespring requires an extension (H063 header).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 15
- distinct cited Lean declarations covered by a current replay receipt: 15
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- tensor product with identity (assumption)
- complete positivity (assumption)
- environment extension (assumption)

## Bottleneck

Complete positivity of a tensor extension, Kraus, Choi and Stinespring forms, and coherence transport above a classical kernel stay imported. The nonnegative product t * ((x + w) * (x + w)) for t at least 0, and the strict negative value t * (-2) for t greater than 0, are one finite scalar case. At t = 0 the product t * (-2) is 0.

## Source status

\[SCOPE FENCE\] CP / coherence transport is the non-forced lift (QM-082-C6); QM_083-C3 local positivity does not force CP

## Review

- PFP review: [dag/derivations/evidence/results/DS-CPTP-COMPLETE-POSITIVITY-IMPORT/reviews/20261019_dynamics_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-CPTP-COMPLETE-POSITIVITY-IMPORT/reviews/20261019_dynamics_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `IMPORTED_ASSUMPTION`; qualifies for E4: yes.
  - narrowest claim: A genuine Bell-input partial-transpose negative witness is computed entrywise and its positive-input and negative-output scalar forms are kernel checked.
  - does not support: Prove full transpose positivity, the native tensor-index transport and a full CP/Stinespring theorem. This counterexample does not derive the physical tensor product or channel law.
  - next test: Prove full transpose positivity, the native tensor-index transport and a full CP/Stinespring theorem. This counterexample does not derive the physical tensor product or channel law.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/CptpChannelsStinespring.lean`

- file: [lean4/CptpChannelsStinespring.lean](../../../../../../lean4/CptpChannelsStinespring.lean)
- sha256 (`bytes`): `a2cc913c5c8c2bcdf1fc029625b52cebeb2ee1c19913e1f886f287bbcddde62a`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `CptpChannelsStinespring`): recorded sha256 `a2cc913c5c8c2bcdf1fc029625b52cebeb2ee1c19913e1f886f287bbcddde62a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build CptpChannelsStinespring`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `stinespring_requires_extension_verified` | yes | yes | yes | module-level | `#print axioms stinespring_requires_extension_verified` |

- counts toward the grade: yes

### Lean: `lean4/CptpCompletePositivity.lean`

- file: [lean4/CptpCompletePositivity.lean](../../../../../../lean4/CptpCompletePositivity.lean)
- sha256 (`bytes`): `29ba1bbdb065043a4e45882a4c17bdaa4b6701caa826aa6f2c8c539c401d4cb0`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_ds-cptp-complete-positivity-import_lean_replay.json (CptpCompletePositivity)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_ds-cptp-complete-positivity-import_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_ds-cptp-complete-positivity-import_lean_replay.json) (module `CptpCompletePositivity`): recorded sha256 `29ba1bbdb065043a4e45882a4c17bdaa4b6701caa826aa6f2c8c539c401d4cb0` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build CptpCompletePositivity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CptpCompletePositivity.bellNonneg` | yes | yes | yes | Quot.sound, propext | `#print axioms CptpCompletePositivity.bellNonneg` |
| `CptpCompletePositivity.mulNonneg` | yes | yes | yes | Quot.sound, propext | `#print axioms CptpCompletePositivity.mulNonneg` |
| `CptpCompletePositivity.mulOfNat` | yes | yes | yes | propext | `#print axioms CptpCompletePositivity.mulOfNat` |
| `CptpCompletePositivity.negMulNeg` | yes | yes | yes | propext | `#print axioms CptpCompletePositivity.negMulNeg` |
| `CptpCompletePositivity.negOut` | yes | yes | yes | Quot.sound, propext | `#print axioms CptpCompletePositivity.negOut` |
| `CptpCompletePositivity.negT` | yes | yes | yes | Quot.sound, propext | `#print axioms CptpCompletePositivity.negT` |
| `CptpCompletePositivity.normSq` | yes | yes | yes | none | `#print axioms CptpCompletePositivity.normSq` |
| `CptpCompletePositivity.pairing` | yes | yes | yes | none | `#print axioms CptpCompletePositivity.pairing` |
| `CptpCompletePositivity.scaleTwice` | yes | yes | yes | Quot.sound, propext | `#print axioms CptpCompletePositivity.scaleTwice` |
| `CptpCompletePositivity.scaled` | yes | yes | yes | propext | `#print axioms CptpCompletePositivity.scaled` |
| `CptpCompletePositivity.squareNonneg` | yes | yes | yes | propext | `#print axioms CptpCompletePositivity.squareNonneg` |
| `CptpCompletePositivity.zeroScale` | yes | yes | yes | none | `#print axioms CptpCompletePositivity.zeroScale` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0266
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall` |
| `QuantumMechanics.DerivationDagQMClosure.ds_gap_measurement_projection_cptp_and_continuous_time_generator_countermodels` | yes | yes | yes | propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_gap_measurement_projection_cptp_and_continuous_time_generator_countermodels` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0266_no_derivation_from_stochastic_kernels_to_complete_positivity.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0266_no_derivation_from_stochastic_kernels_to_complete_positivity.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0266_no_derivation_from_stochastic_kernels_to_complete_positivity.md)
- sha256 (`lf-normalised`): `e8aa175ac634f5410da69a951c4b7cc766b3293580536ecc536a195ecd18f5a4`
- generated view: listed, not counted
- cited in: record TFQ-0266
- counts toward the grade: no

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0267_completely_positive_import_annex.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0267_completely_positive_import_annex.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0267_completely_positive_import_annex.md)
- sha256 (`lf-normalised`): `327ba50e1f22adcf109b389647ecd5375d52629a3ece5b90b7755e17ab4ec771`
- generated view: listed, not counted
- cited in: record TFQ-0267 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:31047098432c406509e13a12c95ce83041a099020c195e61eeb3dfa0d9b10d91#QM_083-C3`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:c223d9defa7e19e64a7c5c8c484d3063f47c07f01d8e763fcc5532ed210e33c0#QM-082-C6`
- `external:sha256:c223d9defa7e19e64a7c5c8c484d3063f47c07f01d8e763fcc5532ed210e33c0#QM-082-C8`

## Absences recorded by the TFQ records

- TFQ-0266 rust: no local rust twin located for external:sha256:19f735a77b55e8182884060c73a1c66ccc64e14b24e1c3d5a173d64f8fe5b024
- TFQ-0266 rust: no local rust twin located for external:sha256:7ecaf8b5a2fd5a4428b83ca6f579e8bda5323dd5ca0b2d87b0138227eb0e5cf3
- TFQ-0266 rust: no local rust twin located for external:sha256:e17359f64c885efb596f3390cf43cc40c25011d24ded59d783982b1eb15318df

## Routes

Incoming (1):

- `DS-R-KERNEL-TO-CPTP` `GAP_NO_DERIVATION`: [DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL](DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL.md) (COMPUTATIONALLY_CHECKED)

Outgoing (2):

- `DS-R-MONOTONE-NONSELECTION` `DERIVED_LEAN`: [DS-QM081-CPTP-MONOTONE-NOT-SELECTING](DS-QM081-CPTP-MONOTONE-NOT-SELECTING.md) (PROVED_LEAN)
- `DS-R-TRACE-NORM-SELECTION` `GAP_NO_DERIVATION`: [DS-QM080-081-TRACE-NORM-CONDITIONAL-SELECTION](DS-QM080-081-TRACE-NORM-CONDITIONAL-SELECTION.md) (OPEN)
