# AUTHF-DTM0-FIXTURES

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the three named fixtures, writeAndHaltMachine writes a mark and reaches its halt state in one transition, the empty-rule machine is stuck at its first step, and the one-row self-loop machine returns fuelExhausted with the looped configuration after one unit of fuel.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

- `computational_no_runnable_test`: 0 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

The self-loop result is exhaustion of one unit of fuel; no theorem says the loop never halts, and no fixture exceeds three rows.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record AUTHF-3 claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Authorization/AuthIncompleteness/DirectTM.lean`

- file: [fm/lean/Authorization/AuthIncompleteness/DirectTM.lean](../../../../../../lean4/AuthIncompleteness/DirectTM.lean)
- sha256 (`bytes`): `7a64ee188f1fbfc2b593571eee43b0996021cd68eb694a4e48b3cb384e20310a`
- cited in: node.lean, node.source, record TFQ-1342
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `AuthIncompleteness.DirectTM`): recorded sha256 `7a64ee188f1fbfc2b593571eee43b0996021cd68eb694a4e48b3cb384e20310a` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains fm/lean/Authorization/AuthIncompleteness/DirectTM.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck` |
| `AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel` |
| `AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt` | yes | yes | yes | propext | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt` |
| `AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt` |
| `AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md`

- file: [dag/derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md](../../../../../../dag/derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md)
- sha256 (`lf-normalised`): `133b1ac191cf11d71306d3da8fd0750aedf55e07f9e0b48f0d0c0a801adb5d42`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1342
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-DTM0-FIXTURES` `COMPUTED`: [AUTHF-DTM0-RULE-MACHINE](AUTHF-DTM0-RULE-MACHINE.md) (DEFINITION), [PGW-RUNS-PAST-DECLARED-BOUNDS](PGW-RUNS-PAST-DECLARED-BOUNDS.md) (OPEN)

Outgoing (0):

