# FQ-CHSH-NORM-ADMISSION-COMPARISON

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For a declared real normed space, unit vectors and contractive linear effects, the CHSH value is bounded by the sum and difference norms and hence by 4. A supplied parallelogram law gives squared bound 8; Mathlib reconstructs the compatible inner product by polarization. Explicit two-dimensional l1 and linfinity witnesses attain 4, and an l2 witness attains 2sqrt2. The common unbiased binary response tables are nonnegative, normalized and no-signalling. A separate nonnegative global mixture of deterministic signs has CHSH bound 2.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 32
- distinct cited Lean declarations covered by a current replay receipt: 28
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- real scalar field and real normed vector space: supplied; finite-dimensional examples have infinite underlying carriers
- contractive effects and two vectors of norm at most one: supplied
- unbiased binary probability rule (1+a*b*E)/4: supplied
- parallelogram law: supplied only for the 2sqrt2 branch
- full coordinate state/effect witnesses: declared finite-dimensional comparison examples

## Bottleneck

No derivation of the norm, quadratic readout, tensor composition or probability law from primitive difference. Parallelogram reconstruction reformulates inner-product geometry; the CHSH ceiling alone is not asserted to characterize it. Probability-table validity does not establish arbitrary composites or sequential instruments. The remaining task is to derive or weaken the geometric premises under explicitly supplied upstream assumptions.

## Source status

Fresh CHSHNormAdmission.lean compilation succeeded on 2026-11-06 with 28 theorem anchors and no warnings. Each audited theorem reports propext, Classical.choice and Quot.sound. Kernel statements retain the supplied norm/effect interface and branch-specific parallelogram premise. General inequalities need no finite-dimension hypothesis. Replay commands, hashes and exact checks are recorded by dag/derivations/evidence/chsh_norm_admission/verify.py in verification.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean`

- file: [fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean](../../../../../../lean4/CHSHNormAdmission.lean)
- sha256 (`bytes`): `d6cad9923f21d57a20dd0ef7216df1c4199e255e52ae50997e8a4953974b1700`
- cited in: node.lean, node.source, record TFQ-2621
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `CHSHNormAdmission`): recorded sha256 `d6cad9923f21d57a20dd0ef7216df1c4199e255e52ae50997e8a4953974b1700` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build CHSHNormAdmission`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CHSHNormAdmission.algebraic_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.algebraic_bound` |
| `CHSHNormAdmission.chsh_le_two_sqrt_two` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.chsh_le_two_sqrt_two` |
| `CHSHNormAdmission.chsh_sq_le_eight` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.chsh_sq_le_eight` |
| `CHSHNormAdmission.correlator_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.correlator_bound` |
| `CHSHNormAdmission.deterministic_local_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.deterministic_local_bound` |
| `CHSHNormAdmission.dual_sum_difference_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.dual_sum_difference_bound` |
| `CHSHNormAdmission.inner_product_implies_parallelogram` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.inner_product_implies_parallelogram` |
| `CHSHNormAdmission.l1_effect_minus` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l1_effect_minus` |
| `CHSHNormAdmission.l1_effect_plus` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l1_effect_plus` |
| `CHSHNormAdmission.l1_fails_parallelogram` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l1_fails_parallelogram` |
| `CHSHNormAdmission.l1_pr_witness` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l1_pr_witness` |
| `CHSHNormAdmission.l2_attainment` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_attainment` |
| `CHSHNormAdmission.l2_effect` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_effect` |
| `CHSHNormAdmission.l2_norm_sq` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_norm_sq` |
| `CHSHNormAdmission.l2_parallelogram` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_parallelogram` |
| `CHSHNormAdmission.l2_upper_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_upper_bound` |
| `CHSHNormAdmission.l2_witness_effects` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_witness_effects` |
| `CHSHNormAdmission.linfty_effect_first` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.linfty_effect_first` |
| `CHSHNormAdmission.linfty_effect_second` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.linfty_effect_second` |
| `CHSHNormAdmission.linfty_pr_witness` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.linfty_pr_witness` |
| `CHSHNormAdmission.marginal_alice` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.marginal_alice` |
| `CHSHNormAdmission.marginal_bob` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.marginal_bob` |
| `CHSHNormAdmission.positive_mixture_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.positive_mixture_bound` |
| `CHSHNormAdmission.probability_nonnegative` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.probability_nonnegative` |
| `CHSHNormAdmission.probability_normalized` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.probability_normalized` |
| `CHSHNormAdmission.probability_recovers_correlator` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.probability_recovers_correlator` |
| `CHSHNormAdmission.reconstructed_polarization` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.reconstructed_polarization` |
| `CHSHNormAdmission.unitEffect_iff_dual_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.unitEffect_iff_dual_bound` |

- counts toward the grade: yes

### Rust: `code/rust/src/chsh_norm_admission/tests/replay.rs`

- file: [code/rust/src/chsh_norm_admission/tests/replay.rs](../../../../../../code/rust/src/chsh_norm_admission/tests/replay.rs)
- sha256 (`bytes`): `cc477b581865535e5f593c97cd5a50aaf7c495c96ef097296301ad1c1a0f9812`
- cited in: node.rust, record TFQ-2621

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `norm_dual_witnesses_and_probability_tables` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_chsh_norm_admission norm_dual_witnesses_and_probability_tables` |
| `replay_matches_the_recorded_receipt` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_chsh_norm_admission replay_matches_the_recorded_receipt` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/norm_frontier.rs`

- file: [code/rust/src/qm/campaigns/norm_frontier.rs](../../../../../../code/rust/src/qm/campaigns/norm_frontier.rs)
- sha256 (`bytes`): `485038eadfd433e5d987cc4fc0ec51e6cce473f32e39b80fe8f2ffea5893654a`
- cited in: node.rust, record TFQ-2621

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_ccr_defect_lower_bounds` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-2621

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche10_chsh_tsirelson_pr_box_tier3_uniqueness_edgewise_l1_and_import_boundaries_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md`

- file: [dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md)
- sha256 (`lf-normalised`): `8cb3c0f16db674f0633dfcfd631c42d7bf5529b081d21a02bf8cc68334084447`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2621
- counts toward the grade: no

## Routes

Incoming (1):

- `FQ-R-CHSH-NORM-ADMISSION-COMPARISON-CONTEXT` `RECORD_PARENT`: [DS-QM073-FINITE-CHSH-AND-PR-BOX](DS-QM073-FINITE-CHSH-AND-PR-BOX.md) (COMPUTATIONALLY_CHECKED)

Outgoing (1):

- `CAW-R-BELL-SPINOR-DETECTOR` `DERIVED_LEAN`: [CAW-BELL-SPINOR-DETECTOR](CAW-BELL-SPINOR-DETECTOR.md) (REFUTED)
