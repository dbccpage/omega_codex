# GP-FIN-GAUSS-MATRIX-ALGEBRA

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `PROVED_LEAN`. Evidence grade: **E4**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Over Gauss-integer coefficients and a finite enumerated report set Q (|Q| = n), every additive homogeneous endomorphism is left multiplication by a unique n x n Gauss-integer matrix; product is composition and conjugate transpose is the adjoint of the admitted pairing. This is M_n(Z\[i\]), not M_n(C).

## Grade

Evidence grade **E4** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: none: all E4 conditions hold

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Gaussian-integer coefficients: assumption
- admitted pairing: assumption

## Bottleneck

Scoped recovery only; spectral theorem, completeness, CPTP, unique tensor, circle, continuous time remain separate imports.

## Source status

Lean-compiled; axioms propext, Quot.sound

## Review

- PFP review: [dag/derivations/evidence/results/GP-FIN-GAUSS-MATRIX-ALGEBRA/reviews/20261019_structure_audit/review_result.json](../../../../../../dag/derivations/evidence/results/GP-FIN-GAUSS-MATRIX-ALGEBRA/reviews/20261019_structure_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Finite Gauss-integer matrix recovery, uniqueness, composition and adjoint laws are rechecked generally on the source finite enumeration interface; exact native 2x2 examples independently verify the concrete laws.
  - does not support: Gaussian coefficients, linearity, finite enumeration and pairing remain assumptions. M_n(Z\[i\]) supplies neither M_n(C), spectral completeness, CPTP, unique tensor nor continuous time.
  - next test: Gaussian coefficients, linearity, finite enumeration and pairing remain assumptions. M_n(Z\[i\]) supplies neither M_n(C), spectral completeness, CPTP, unique tensor nor continuous time.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-1037
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra` |

- counts toward the grade: yes

### Lean: `lean4/HilbertWalkGleasonFin.lean`

- file: [lean4/HilbertWalkGleasonFin.lean](../../../../../../lean4/HilbertWalkGleasonFin.lean)
- sha256 (`bytes`): `a33c2aa3109d5a5c9cf79e8e032720afc39d76841c9ee781eedaddb13c98b0d9`
- cited in: node.lean, record TFQ-1037
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `HilbertWalkGleasonFin`): recorded sha256 `a33c2aa3109d5a5c9cf79e8e032720afc39d76841c9ee781eedaddb13c98b0d9` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build HilbertWalkGleasonFin`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `finite_gauss_matrix_algebra` | yes | yes | yes | Quot.sound, propext | `#print axioms finite_gauss_matrix_algebra` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/matrix_recovery.rs`

- file: [code/rust/src/qm/campaigns/matrix_recovery.rs](../../../../../../code/rust/src/qm/campaigns/matrix_recovery.rs)
- sha256 (`bytes`): `39d9df798f6a03f1e03542863122b8c3b6cf59e553f62ad6278c80f8b8ccce0c`
- cited in: node.rust, record TFQ-1037

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_t17_rank_and_deficiency` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1037

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche5_full_dag_177_node_coverage_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/report_fiber.rs`

- file: [code/rust/src/qm/report_fiber.rs](../../../../../../code/rust/src/qm/report_fiber.rs)
- sha256 (`bytes`): `8d8da012c9dca8e7c12c810727f5b8f858e80ea56ac0cb92b8dd808c5ed9f3ef`
- cited in: node.rust, record TFQ-1037
- check: `cd code/rust && cargo test -p theory_of_finite_qm finite_witnesses_and_invalid_hosts`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `finite_witnesses_and_invalid_hosts` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm finite_witnesses_and_invalid_hosts` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1037_gp_fin_gauss_matrix_algebra.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1037_gp_fin_gauss_matrix_algebra.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1037_gp_fin_gauss_matrix_algebra.md)
- sha256 (`lf-normalised`): `037b06489808168ca9e628d8da4f488d9998d87aaf3ad1c109bead6a77fc3370`
- generated view: listed, not counted
- cited in: record TFQ-1037
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:f4ef85f405ba846ddf92fd6bbd8fc7aaa86d658c4678b4b841989f2cb97ee004:211`

## Routes

Incoming (1):

- `X-R-GAUSS-ALGEBRA-FROM-Z-I` `DERIVED_LEAN`: [L1-IMP-COMPLEX-FIELD](L1-IMP-COMPLEX-FIELD.md) (PROVED_LEAN)

Outgoing (1):

- `APP-R-MUB-EXACT-PROJECTORS` `CONDITIONAL_ON_IMPORT`: [MUB-EXACT-PROJECTORS](MUB-EXACT-PROJECTORS.md) (DEFINITION)
