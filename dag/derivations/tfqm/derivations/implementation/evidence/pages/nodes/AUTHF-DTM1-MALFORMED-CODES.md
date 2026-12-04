# AUTHF-DTM1-MALFORMED-CODES

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> decodeMachine returns none on the four named lists \[\], \[0,0,0,1\], \[0,0,2,1,0,0\] and \[0,0,0,1,0,3\].

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `computational_no_runnable_test`: 0 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

Four named inputs only; no theorem characterizes the full domain of decodeMachine.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record invalid_symbol_tag_is_rejected claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Authorization/AuthIncompleteness/TokenCode.lean`

- file: [fm/lean/Authorization/AuthIncompleteness/TokenCode.lean](../../../../../../lean4/AuthIncompleteness/TokenCode.lean)
- sha256 (`bytes`): `462875c362c83b192c5e491df86655258c973a13ea740d4e1cee06360f88240a`
- cited in: node.lean, node.source, record TFQ-1345
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `AuthIncompleteness.TokenCode`): recorded sha256 `462875c362c83b192c5e491df86655258c973a13ea740d4e1cee06360f88240a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains fm/lean/Authorization/AuthIncompleteness/TokenCode.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected` |
| `AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected` |
| `AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected` |
| `AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md`

- file: [dag/derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md](../../../../../../dag/derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md)
- sha256 (`lf-normalised`): `cba9a662d5957ecc37aec64d01a28eee59d17fff29baf35303cbb8e32b16d5a4`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1345
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-DTM1-MALFORMED-CODES` `COMPUTED`: [AUTHF-DTM1-TOKEN-GRAMMAR](AUTHF-DTM1-TOKEN-GRAMMAR.md) (DEFINITION)

Outgoing (0):

