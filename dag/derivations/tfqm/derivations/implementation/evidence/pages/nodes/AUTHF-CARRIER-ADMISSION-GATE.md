# AUTHF-CARRIER-ADMISSION-GATE

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The recovered candidate record stays globally open: for AIT-DTM0 only syntax, execution semantics, adequacy and replay closure are partial and universality, extensionality, nontriviality and effective reduction are open, and PO-022, PO-023 and AIT-PACKET4 are open; the validator refuses any selection or admission.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 7
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Adequacy, replay closure, extensionality, nontriviality and effective reduction stay outside this slice. The other three candidate identifiers stay outside it. A frozen carrier and a Rice-style claim stay open. The structural validator over the whole JSON record stays with the cited Rust check.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record AUTHF-24 claims OPEN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Studies/CarrierAdmissionGate.lean`

- file: [fm/lean/Studies/CarrierAdmissionGate.lean](../../../../../../lean4/CarrierAdmissionGate.lean)
- sha256 (`bytes`): `b46343a865ba097ebb45a6bbfe291846b510a69259bd4d98a5c5e64e39cc59be`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_authf-carrier-admission-gate_lean_replay.json (CarrierAdmissionGate), receipt dag/derivations/evidence/lean_receipts/pr_372_review_replay.json (CarrierAdmissionGate), record TFQ-1362
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_authf-carrier-admission-gate_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_authf-carrier-admission-gate_lean_replay.json) (module `CarrierAdmissionGate`): recorded sha256 `b46343a865ba097ebb45a6bbfe291846b510a69259bd4d98a5c5e64e39cc59be` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_372_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_372_review_replay.json) (module `CarrierAdmissionGate`): recorded sha256 `b46343a865ba097ebb45a6bbfe291846b510a69259bd4d98a5c5e64e39cc59be` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build CarrierAdmissionGate`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CarrierAdmissionGate.directCeilings` | yes | yes | yes | none | `#print axioms CarrierAdmissionGate.directCeilings` |
| `CarrierAdmissionGate.directNotSelected` | yes | yes | yes | none | `#print axioms CarrierAdmissionGate.directNotSelected` |
| `directCeilings` | yes | yes | yes | none | `#print axioms directCeilings` |
| `directNotSelected` | yes | yes | yes | none | `#print axioms directNotSelected` |

- counts toward the grade: yes

### Rust: `code/rust/src/auth_incompleteness/carrier_candidates.rs`

- file: [code/rust/src/auth_incompleteness/carrier_candidates.rs](../../../../../../code/rust/src/auth_incompleteness/carrier_candidates.rs)
- sha256 (`bytes`): `c7e8978a764f7b167002edde0ab1d9acc03179f392876cc1100e2a94752fe5eb`
- cited in: node.rust, node.source, record TFQ-1362

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `mutation_cases` (rust_symbol) | yes | yes | yes | - | - |
| `validate_record` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/auth_incompleteness/tests/carrier_candidates.rs`

- file: [code/rust/src/auth_incompleteness/tests/carrier_candidates.rs](../../../../../../code/rust/src/auth_incompleteness/tests/carrier_candidates.rs)
- sha256 (`bytes`): `4fff4436970283809f0d3682df565f838ac5317974a93d6a488abd04042af4f3`
- cited in: node.rust, record TFQ-1362
- check: `cd code/rust && cargo test -p tfqm_auth_incompleteness record_is_globally_open_and_selects_nothing`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `record_is_globally_open_and_selects_nothing` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_auth_incompleteness record_is_globally_open_and_selects_nothing` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json`

- file: [atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json](../../../../../../atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/computability_carrier_candidates.json)
- sha256 (`lf-normalised`): `4af4d2ba26a0ea47b0f184523a2d7238d4e91d317cb526968e5ebe9bcbb1d102`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md`

- file: [dag/derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md](../../../../../../dag/derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md)
- sha256 (`lf-normalised`): `1ad31d8c8222d76a2af48030556c4e3d6eaec6690b7b816f18f0c127f705d59a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1362
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-CARRIER-ADMISSION-GATE` `GAP_NO_DERIVATION`: [PGW-GENESIS-FREEZE-ENDPOINT-LEDGER](PGW-GENESIS-FREEZE-ENDPOINT-LEDGER.md) (DEFINITION)

Outgoing (0):

