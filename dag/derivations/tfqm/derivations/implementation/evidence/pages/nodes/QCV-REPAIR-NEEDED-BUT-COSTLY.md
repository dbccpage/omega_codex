# QCV-REPAIR-NEEDED-BUT-COSTLY

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The union-bound recurrence p(k+1) = a*p(k) with a \>= 1 and p(0) \> 0 does not tend to zero; for 2 \<= a \<= b fault locations the certified threshold 1/pairCount(b) is at most 1/pairCount(a).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The location counts are declared; nothing here says how many repair locations a physical code needs.

## Source status

dag/derivations/29_computation/quantum_computation_self_obstruction.md record QCV-Q1C claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Computation/QcConcatenation.lean`

- file: [fm/lean/Math/Computation/QcConcatenation.lean](../../../../../../lean4/QcConcatenation.lean)
- sha256 (`bytes`): `5fea043a891ddf38414c7d169710a95f54e3f28b7b94fc11bd96ecef69541c63`
- cited in: node.lean, record TFQ-1317
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `QcConcatenation`): recorded sha256 `5fea043a891ddf38414c7d169710a95f54e3f28b7b94fc11bd96ecef69541c63` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build QcConcatenation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `lin_closed` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms lin_closed` |
| `lin_not_goesToZero` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms lin_not_goesToZero` |
| `pairCount_mono` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms pairCount_mono` |
| `threshold_decreases_with_repair` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms threshold_decreases_with_repair` |

- counts toward the grade: yes

### Rust: `code/rust/src/qm/campaigns/qc_self_obstruction.rs`

- file: [code/rust/src/qm/campaigns/qc_self_obstruction.rs](../../../../../../code/rust/src/qm/campaigns/qc_self_obstruction.rs)
- sha256 (`bytes`): `7ec8808a14754317eca2df6528a90985a6cbbaaddbf17c611cd236cd45eef4e3`
- cited in: node.rust, record TFQ-1317

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `linear_level` (rust_symbol) | yes | yes | yes | - | - |
| `pair_count` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/quantum_computation_self_obstruction.md`

- file: [dag/derivations/29_computation/quantum_computation_self_obstruction.md](../../../../../../dag/derivations/29_computation/quantum_computation_self_obstruction.md)
- sha256 (`lf-normalised`): `f57270ed9e471cca900e4eb66f415f7204fa6eb5b924d9f768d21b88867d88c1`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md`

- file: [dag/derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md](../../../../../../dag/derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md)
- sha256 (`lf-normalised`): `50e56a29d575c557e5ca678cf853a75651c3e96f87cc3c094796d66fe135b6bf`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1317
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt`

- file: [dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt](../../../../../../dag/derivations/evidence/axiom_reports/quantum_computation_self_obstruction_axioms.txt)
- sha256 (`lf-normalised`): `b4c803ee2b1a4fe8af1d9d92a351fb11c61d2791bea01a5b7cd3dd7c1623af81`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-QCV-REPAIR-NEEDED-BUT-COSTLY` `DERIVED_LEAN`: [QCV-SELF-OBSTRUCTION-MODEL](QCV-SELF-OBSTRUCTION-MODEL.md) (DEFINITION)

Outgoing (0):

