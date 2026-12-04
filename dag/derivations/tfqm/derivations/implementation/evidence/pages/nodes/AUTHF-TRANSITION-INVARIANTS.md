# AUTHF-TRANSITION-INVARIANTS

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The four-configuration transition table maps every configuration to one that cleanTerminalContract accepts, so it preserves that contract, and it does not preserve markedCellContract because runningMarked is accepted while its successor runningBlank is not.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 4
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Two supplied Boolean contracts on one finite table; nothing is said about transition systems in general.

## Source status

atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md record transition_preserves_clean_terminal_contract claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean`

- file: [fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean](../../../../../../lean4/AuthIncompleteness/TapeTransition.lean)
- sha256 (`bytes`): `107069b58a46297b84b5eb2bd7366a5bdc16ce6a4564a444b80f1b69feb87ebd`
- cited in: node.lean, node.source, record TFQ-1354
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `AuthIncompleteness.TapeTransition`): recorded sha256 `107069b58a46297b84b5eb2bd7366a5bdc16ce6a4564a444b80f1b69feb87ebd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: none; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains fm/lean/Authorization/AuthIncompleteness/TapeTransition.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace` |
| `AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract` |
| `AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract` |
| `AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract` | yes | yes | yes | none | `#print axioms AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md`

- file: [atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md](../../../../../../atlas/archive/papers/foundations/authorization_incompleteness/evidence/original/formal_binding_manifest.md)
- sha256 (`lf-normalised`): `50b2673ad6e6ce3e8f3cba55fbcc848fac64db21600db6e8d1a9e63e96b7f915`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md`

- file: [dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md](../../../../../../dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md)
- sha256 (`lf-normalised`): `d8765decdc2a339f2e4748d2246029c1f758b83cabd0496bfc31fb73628b5a00`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1354
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-AUTHF-TRANSITION-INVARIANTS` `DERIVED_LEAN`: [AUTHF-DTM0-RULE-MACHINE](AUTHF-DTM0-RULE-MACHINE.md) (DEFINITION)

Outgoing (1):

- `APP-R-AUTHF-TRANSITION-ADEQUACY` `DERIVED_LEAN`: [AUTHF-TRANSITION-ADEQUACY](AUTHF-TRANSITION-ADEQUACY.md) (PROVED_LEAN)
