# AUTHF-DTM0-HALT-IFF-STATE

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For every DTM0 machine and configuration, step returns halted exactly when the configuration's state equals the machine's halt state, and execute then returns halted at every fuel budget.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

This fixes what a declared halt means in DTM0; it is not a statement about halting of runs and selects no terminal policy.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record step_halted_iff_declared_halt claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean`

- file: [fm/lean/Authorization/AuthIncompleteness/DirectTM.lean](../../../../../../lean4/AuthIncompleteness/DirectTM.lean)
- sha256 (`bytes`): `7a64ee188f1fbfc2b593571eee43b0996021cd68eb694a4e48b3cb384e20310a`
- cited in: node.lean, node.source, record TFQ-1341
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `AuthIncompleteness.DirectTM`): recorded sha256 `7a64ee188f1fbfc2b593571eee43b0996021cd68eb694a4e48b3cb384e20310a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains fm/lean/Authorization/AuthIncompleteness/DirectTM.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt` |
| `AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md`

- file: [dag/derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md](../../../../../../dag/derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md)
- sha256 (`lf-normalised`): `fae8c95a1e41a476c21a97a68ecb3c0aa20c3f87e0c0d73ebd9a674377cac3b1`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1341
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-DTM0-HALT-IFF-STATE` `DERIVED_LEAN`: [AUTHF-DTM0-RULE-MACHINE](AUTHF-DTM0-RULE-MACHINE.md) (DEFINITION)

Outgoing (0):

