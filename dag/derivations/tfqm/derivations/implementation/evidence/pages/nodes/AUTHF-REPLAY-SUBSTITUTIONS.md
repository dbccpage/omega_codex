# AUTHF-REPLAY-SUBSTITUTIONS

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Under authorizeTrueRoot, verify returns contractRejected for the invalid submission that sets selfPass, returns bindingRejected for the checker, contract-version and schema-version substitutions, issues a receipt that replays the valid submission as verified, and rejects the invalid payload as a substitution.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 6
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `computational_no_runnable_test`: 0 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

Six rfl facts on five named submissions; the model does not prove that every substitution is caught.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record self_pass_cannot_authorize_invalid_content claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Authorization/AuthIncompleteness/Replay.lean`

- file: [fm/lean/Authorization/AuthIncompleteness/Replay.lean](../../../../../../lean4/AuthIncompleteness/Replay.lean)
- sha256 (`bytes`): `5d1411fd9a1b692f18bbe037dc42532911d7468415ea5ae0bcd91d64f7463362`
- cited in: node.lean, node.source, record TFQ-1357
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `AuthIncompleteness.Replay`): recorded sha256 `5d1411fd9a1b692f18bbe037dc42532911d7468415ea5ae0bcd91d64f7463362` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains fm/lean/Authorization/AuthIncompleteness/Replay.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected` |
| `AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected` |
| `AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission` |
| `AuthorizationIncompleteness.ReplayPacketBindingModels.replay_rejects_payload_substitution` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.replay_rejects_payload_substitution` |
| `AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected` |
| `AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1357_authf_replay_substitutions.md`

- file: [dag/derivations/29_computation/tfq_1357_authf_replay_substitutions.md](../../../../../../dag/derivations/29_computation/tfq_1357_authf_replay_substitutions.md)
- sha256 (`lf-normalised`): `3e02ff21eda80a805232c256b0f3d2fe0653fa0676e784fdefed88f29059c5d0`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1357
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-REPLAY-SUBSTITUTIONS` `COMPUTED`: [AUTHF-REPLAY-BOUND-SUBMISSION](AUTHF-REPLAY-BOUND-SUBMISSION.md) (PROVED_LEAN)

Outgoing (0):

