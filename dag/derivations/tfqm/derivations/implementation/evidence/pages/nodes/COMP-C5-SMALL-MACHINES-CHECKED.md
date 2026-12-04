# COMP-C5-SMALL-MACHINES-CHECKED

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Rust: a binary incrementer on inputs 0 to 40 with 0 to 2 padding cells (steps 2c+1, value n+1), the two-state busy beaver in the TM0 form (12 steps, 4 ones), step simulation on all 3150 small configurations of that machine, and all 6561 two-state two-symbol TM0 machines for 20 steps from the blank tape (genesis_tm_census.rs); Lean: one write-and-halt machine.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 7
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 4
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Finite instances; they are not a proof for other machines.

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C5d claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Studies/GenesisCompTM.lean`

- file: [fm/lean/Studies/GenesisCompTM.lean](../../../../../../lean4/GenesisCompTM.lean)
- sha256 (`bytes`): `5e02374ea98ced960a8d3deef1dd84f1b0d053ef00b268d66804af665e2dfe5c`
- cited in: node.lean, record TFQ-1302
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisCompTM`): recorded sha256 `5e02374ea98ced960a8d3deef1dd84f1b0d053ef00b268d66804af665e2dfe5c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisCompTM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `writeOne_halts` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms writeOne_halts` |

- counts toward the grade: yes

### Rust: `code/rust/src/wdp/genesis_tm.rs`

- file: [code/rust/src/wdp/genesis_tm.rs](../../../../../../code/rust/src/wdp/genesis_tm.rs)
- sha256 (`bytes`): `5ac31a360716dd646e3aa897a7a1fe2e73d74246e262aa4bc93fd9e8df720cb4`
- cited in: node.rust, node.source, record TFQ-1302

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `busy_beaver_2` (rust_symbol) | yes | yes | yes | - | - |
| `busy_beaver_2_matches_machine` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp busy_beaver_2_matches_machine` |
| `incrementer` (rust_symbol) | yes | yes | yes | - | - |
| `incrementer_matches_machine_for_all_small_inputs` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp incrementer_matches_machine_for_all_small_inputs` |
| `step_simulation_holds_on_every_small_configuration` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp step_simulation_holds_on_every_small_configuration` |

- counts toward the grade: yes

### Rust: `code/rust/tests/genesis_tm_census.rs`

- file: [code/rust/tests/genesis_tm_census.rs](../../../../../../code/rust/tests/genesis_tm_census.rs)
- sha256 (`bytes`): `e575a27c73975a3c28a35b68dc6771968dd4cdfe75ce728c64ebbe9973300c7d`
- cited in: node.rust, record TFQ-1302
- check: `cd code/rust && cargo test -p theory_of_finite_qm --test genesis_tm_census all_6561_two_state_machines_simulate_for_20_steps`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `all_6561_two_state_machines_simulate_for_20_steps` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm --test genesis_tm_census all_6561_two_state_machines_simulate_for_20_steps` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md`

- file: [dag/derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md](../../../../../../dag/derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md)
- sha256 (`lf-normalised`): `9fa9a05e2070e2ab11e1b79fe6759ec1f11eb8ff13288d071aec7c9b2f6cf053`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1302
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C5-SMALL-MACHINES-CHECKED` `COMPUTED`: [COMP-C5-CLOSURES-HALTING](COMP-C5-CLOSURES-HALTING.md) (PROVED_LEAN)

Outgoing (0):

