# FQ-GAP-CORPUS-REWRITE

Stage: [FINITE_QM_CORE](../stages/FINITE_QM_CORE.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The whole-program QM rewrite is not complete; the consolidation narrows its scope without discharging it.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Complete or retire the rewrite; no derivation content.

## Source status

GAP-F001-S000-003 (book lifecycle admission); deferred tag in book README

## Review

- PFP review: [dag/derivations/evidence/results/FQ-GAP-CORPUS-REWRITE/reviews/20261019_scope_audit/review_result.json](../../../../../../dag/derivations/evidence/results/FQ-GAP-CORPUS-REWRITE/reviews/20261019_scope_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `consistent`; prior status `OPEN`; qualifies for E4: yes.
  - narrowest claim: The captured source scope is inventoried with exact byte/newline/literal counts and cryptographic source custody; a proper subset cannot discharge a missing obligation.
  - does not support: Create a claim-by-claim whole-corpus rewrite/retirement ledger with original exit contracts and independently checked content; captured filenames and constant flags cannot supply it.
  - next test: Create a claim-by-claim whole-corpus rewrite/retirement ledger with original exit contracts and independently checked content; captured filenames and constant flags cannot supply it.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-1024
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.fq_gap_c500_ten_blocks_and_custody_axiom_audit_certificate` | yes | yes | yes | module-level | `#print axioms QuantumMechanics.DerivationDagQMClosure.fq_gap_c500_ten_blocks_and_custody_axiom_audit_certificate` |
| `QuantumMechanics.DerivationDagQMClosure.l1_minkowski_sqrt_decoherence_and_scoped_custody_witness` | yes | yes | yes | module-level | `#print axioms QuantumMechanics.DerivationDagQMClosure.l1_minkowski_sqrt_decoherence_and_scoped_custody_witness` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/dag_witnesses.rs`

- file: [code/rust/src/qm/dag_witnesses.rs](../../../../../../code/rust/src/qm/dag_witnesses.rs)
- sha256 (`bytes`): `fc8ee738e39d25e4ee2fc22aa891966c1d50bcde83021daa91b7e537421956d6`
- cited in: node.rust, record TFQ-1024

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `verify_tranche5_full_dag_177_node_coverage_witness` (rust_symbol) | yes | yes | yes | - | - |
| `verify_tranche6_conditional_and_open_boundary_certificates_witness` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml`

- file: [atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml](../../../../../../atlas/archive/finite_quantum_mechanics/claims/gap_register.yaml)
- sha256 (`lf-normalised`): `722a38e963f9ae31ac005968a71e39dff5964e452f5aca1e5cb4506dc0ece190`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/10_finite_qm_core/tfq_1024_fq_gap_corpus_rewrite.md`

- file: [dag/derivations/10_finite_qm_core/tfq_1024_fq_gap_corpus_rewrite.md](../../../../../../dag/derivations/10_finite_qm_core/tfq_1024_fq_gap_corpus_rewrite.md)
- sha256 (`lf-normalised`): `97311e225aff22b74574adaabdd786dd8746129e2c2d4d6a49e85decfe432315`
- generated view: listed, not counted
- cited in: record TFQ-1024
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche6_conditional_and_open_boundary_certificates_witness`

## Routes

Incoming (0):


Outgoing (0):


No incoming route.
