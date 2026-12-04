# QCV-CONCATENATION-THRESHOLD-DICHOTOMY

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the recurrence p(k+1) = c*p(k)^2 over Q, c*p(k) = (c*p(0))^(2^k); for c \> 0 and p(0) \>= 0: if c*p(0) \< 1 then p(k) tends to zero with c*p(k) \<= (c*p(0))^(k+1) and, for c*p(0) \<= 1/2, p(k) \<= (1/2)^(2^k)/c; if c*p(0) = 1 then p(k) = 1/c for all k; if c*p(0) \> 1 then p(k) diverges; so p(k) tends to zero iff p(0) \< 1/c.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 15
- distinct cited Lean declarations covered by a current replay receipt: 9
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The recurrence is the hypothesis; no noise model is shown to obey it and no constant c is computed for any code.

## Source status

dag/derivations/29_computation/quantum_computation_self_obstruction.md record QCV-Q2 claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Computation/QcConcatenation.lean`

- file: [fm/lean/Math/Computation/QcConcatenation.lean](../../../../../../lean4/QcConcatenation.lean)
- sha256 (`bytes`): `5fea043a891ddf38414c7d169710a95f54e3f28b7b94fc11bd96ecef69541c63`
- cited in: node.lean, record TFQ-1319
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `QcConcatenation`): recorded sha256 `5fea043a891ddf38414c7d169710a95f54e3f28b7b94fc11bd96ecef69541c63` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build QcConcatenation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `conc_closed` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms conc_closed` |
| `conc_eq_div` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms conc_eq_div` |
| `fixed_point` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms fixed_point` |
| `goesToZero_iff_below_threshold` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms goesToZero_iff_below_threshold` |
| `sub_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms sub_bound` |
| `sub_half_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms sub_half_bound` |
| `super_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms super_bound` |
| `super_diverges` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms super_diverges` |
| `threshold_trichotomy` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms threshold_trichotomy` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/qc_self_obstruction.rs`

- file: [code/rust/src/qm/campaigns/qc_self_obstruction.rs](../../../../../../code/rust/src/qm/campaigns/qc_self_obstruction.rs)
- sha256 (`bytes`): `7ec8808a14754317eca2df6528a90985a6cbbaaddbf17c611cd236cd45eef4e3`
- cited in: node.rust, record TFQ-1319

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `classify` (rust_symbol) | yes | yes | yes | - | - |
| `conc` (rust_symbol) | yes | yes | yes | - | - |
| `conc_closed_holds` (rust_symbol) | yes | yes | yes | - | - |
| `first_level_above` (rust_symbol) | yes | yes | yes | - | - |
| `first_level_below` (rust_symbol) | yes | yes | yes | - | - |
| `half_bound_holds` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/quantum_computation_self_obstruction.md`

- file: [dag/derivations/29_computation/quantum_computation_self_obstruction.md](../../../../../../dag/derivations/29_computation/quantum_computation_self_obstruction.md)
- sha256 (`lf-normalised`): `f57270ed9e471cca900e4eb66f415f7204fa6eb5b924d9f768d21b88867d88c1`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md`

- file: [dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md](../../../../../../dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md)
- sha256 (`lf-normalised`): `26ef68ef63f3e65649d184a4f08785d05fd303e78a1f93643bf64b4d28b44fd4`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1319
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt`

- file: [dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt](../../../../../../dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt)
- sha256 (`lf-normalised`): `b4c803ee2b1a4fe8af1d9d92a351fb11c61d2791bea01a5b7cd3dd7c1623af81`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-QCV-CONCATENATION-THRESHOLD-DICHOTOMY` `DERIVED_LEAN`: [QCV-SELF-OBSTRUCTION-MODEL](QCV-SELF-OBSTRUCTION-MODEL.md) (DEFINITION), [QCV-IMPORT-THRESHOLD-THEOREM](QCV-IMPORT-THRESHOLD-THEOREM.md) (IMPORTED_ASSUMPTION)

Outgoing (1):

- `APP-R-QCV-OVERHEAD-GROWTH-CRITERION` `DERIVED_LEAN`: [QCV-OVERHEAD-GROWTH-CRITERION](QCV-OVERHEAD-GROWTH-CRITERION.md) (PROVED_LEAN)
