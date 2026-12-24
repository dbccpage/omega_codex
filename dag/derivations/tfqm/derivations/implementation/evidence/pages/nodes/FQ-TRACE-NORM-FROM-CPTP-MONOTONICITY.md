# FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If norms N_n on Herm_0(n,C) satisfy N_m(Phi(X)) \<= N_n(X) for every CPTP map Phi : M_n(C) -\> M_m(C), then there is one c \> 0 with N_n = c ||.||_1 on every nonzero space. Holds on the full stated channel and matrix domain; not a selection of that domain from primitive difference.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 16
- distinct cited Lean declarations covered by a current replay receipt: 16
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- complex matrices and full CPTP class (assumption)

## Bottleneck

In Lean for every dimension and every channel given in Kraus (operator-sum) form: lean4/TraceNormCptpMonotone.lean::TraceNormCptpMonotone.traceNorm_of_cptp_monotone, built with zero sorry and only propext, Classical.choice and Quot.sound (receipt dag/derivations/evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json). Kraus-form maps are shown trace preserving, Hermiticity preserving and completely positive in the module, so the hypothesis quantified over them is implied by the hypothesis over the full CPTP class. Not formalized and not needed: the converse Choi-Kraus statement that every CPTP map has a Kraus form. The trace norm is defined as the sum of the absolute values of the Mathlib eigenvalues of a Hermitian matrix.

## Source status

paper s11.3 theorem with proof; full theorem in Lean (TraceNormCptpMonotone.lean, 2026-11-08); scale-only version also in TraceZeroDuality.lean

## Review

- PFP review: [dag/derivations/evidence/results/FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY/reviews/20261019_structure_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-TRACE-NORM-FROM-CPTP-MONOTONICITY/reviews/20261019_structure_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Exact squared trace norms for the stated 2x2 trace-zero Hermitian family contract under the admitted diagonal pinching; the scalar inequality and positive rescaling implication are kernel checked.
  - does not support: Prove the norm-family uniqueness theorem over all dimensions and the full CPTP class. Diagonal pinching and a scale family are necessary controls, not that theorem.
  - next test: Prove the norm-family uniqueness theorem over all dimensions and the full CPTP class. Diagonal pinching and a scale family are necessary controls, not that theorem.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-0263 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.trace_zero_pinching_contraction` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.trace_zero_pinching_contraction` |

- counts toward the grade: yes

### Lean: `lean4/TraceNormCptpMonotone.lean`

- file: [lean4/TraceNormCptpMonotone.lean](../../../../../../lean4/TraceNormCptpMonotone.lean)
- sha256 (`bytes`): `76bce2d8b9bd12d0731d9c771cec01c51446f321a2bab7e3f4930e6e29f43364`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json (TraceNormCptpMonotone)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fq-trace-norm-from-cptp-monotonicity_lean_replay.json) (module `TraceNormCptpMonotone`): recorded sha256 `76bce2d8b9bd12d0731d9c771cec01c51446f321a2bab7e3f4930e6e29f43364` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build TraceNormCptpMonotone`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `TraceNormCptpMonotone.Herm0` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.Herm0` |
| `TraceNormCptpMonotone.KrausChannel` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.KrausChannel` |
| `TraceNormCptpMonotone.KrausChannel.completelyPositive` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.KrausChannel.completelyPositive` |
| `TraceNormCptpMonotone.KrausChannel.isHermitian_apply` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.KrausChannel.isHermitian_apply` |
| `TraceNormCptpMonotone.KrausChannel.trace_apply` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.KrausChannel.trace_apply` |
| `TraceNormCptpMonotone.NormFamily` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.NormFamily` |
| `TraceNormCptpMonotone.NormFamily.eq_of_cptp_monotone` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.NormFamily.eq_of_cptp_monotone` |
| `TraceNormCptpMonotone.measure_apply` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.measure_apply` |
| `TraceNormCptpMonotone.prepare_apply` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.prepare_apply` |
| `TraceNormCptpMonotone.sum_Q` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.sum_Q` |
| `TraceNormCptpMonotone.sum_eigenvalues_smul_Q` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.sum_eigenvalues_smul_Q` |
| `TraceNormCptpMonotone.traceNorm` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.traceNorm` |
| `TraceNormCptpMonotone.traceNorm_of_cptp_monotone` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.traceNorm_of_cptp_monotone` |
| `TraceNormCptpMonotone.traceNorm_sz` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms TraceNormCptpMonotone.traceNorm_sz` |

- counts toward the grade: yes

### Lean: `lean4/TraceZeroDuality.lean`

- file: [lean4/TraceZeroDuality.lean](../../../../../../lean4/TraceZeroDuality.lean)
- sha256 (`bytes`): `faafda639fbe1ea89ef890d9fe55577695627a4062e33127a749aee1cb0ce091`
- cited in: node.lean, record TFQ-0186 (shared)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `TraceZeroDuality`): recorded sha256 `faafda639fbe1ea89ef890d9fe55577695627a4062e33127a749aee1cb0ce091` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build TraceZeroDuality`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `trace_zero_duality_gap_zero` | yes | yes | yes | Quot.sound, propext | `#print axioms trace_zero_duality_gap_zero` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md`

- file: [atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md](../../../../../../atlas/archive/finite_quantum_mechanics/finite_quantum_mechanics.md)
- sha256 (`lf-normalised`): `85ca7b22b1c1e360a4c17ad8a9e0bddae03433592585b01d23a74cd09c82929e`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_0263_trace_norm_under_a_supplied_cptp_family.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_0263_trace_norm_under_a_supplied_cptp_family.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_0263_trace_norm_under_a_supplied_cptp_family.md)
- sha256 (`lf-normalised`): `fa92021317297fd890d11296771c0b111faab8e0926b52ab6bb0ad1bf7e23191`
- generated view: listed, not counted
- cited in: record TFQ-0263 (shared)
- counts toward the grade: no

### Documents and data: `dag/derivations/22_implementation_sibling/tfq_0186_do_not_treat_tracezeroduality_lean_as_a_lean_formalization_of_the_k_2_3_quotients.md`

- file: [dag/derivations/22_implementation_sibling/tfq_0186_do_not_treat_tracezeroduality_lean_as_a_lean_formalization_of_the_k_2_3_quotients.md](../../../../../../dag/derivations/22_implementation_sibling/tfq_0186_do_not_treat_tracezeroduality_lean_as_a_lean_formalization_of_the_k_2_3_quotients.md)
- sha256 (`lf-normalised`): `d9b92ff4cba81799d446e51521f612d179281a600873c0532f3ee1604548de1f`
- generated view: listed, not counted
- cited in: record TFQ-0186 (shared)
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_fq_core_and_k23_duality_witness`
- `external:sha256:8de9a137f60908341dba42d28fa768bf1da772772d76f839787a5fcc9b56f170::TraceNormCertificate`

## Absences recorded by the TFQ records

- TFQ-0186 python: no local python twin located for external:sha256:268cb7c97325e28274aeeb256645a51550ea6e687fa42b12343e4c63215430ad
- TFQ-0186 rust: not located
- TFQ-0263 python: no local python twin located for atlas/archive/finite_quantum_mechanics/python/finite_qm
- TFQ-0263 rust: no local rust twin located for external:sha256:19f735a77b55e8182884060c73a1c66ccc64e14b24e1c3d5a173d64f8fe5b024
- TFQ-0263 rust: no local rust twin located for external:sha256:8de9a137f60908341dba42d28fa768bf1da772772d76f839787a5fcc9b56f170

## Routes

Incoming (1):

- `FQ-R-TRACE-NORM` `DERIVED_LEAN`: [FQ-CPTP-CLASS-DEFINITION](FQ-CPTP-CLASS-DEFINITION.md) (DEFINITION)

Outgoing (1):

- `FQ-R-TRACE-ZERO-DUAL` `COMPUTED`: [FQ-TRACE-ZERO-DUALITY-K23](FQ-TRACE-ZERO-DUALITY-K23.md) (COMPUTATIONALLY_CHECKED)
