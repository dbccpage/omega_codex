# COMP-C3-RUNNER-NEEDS-BLANKS

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The one-state machine that moves right forever reaches words of every length under the TM0 encoding, so its bounded search is closed at no bound and the bounded decider returns boundExceeded at every bound; any regime that reaches arbitrarily long words is closed at no bound.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 8
- distinct cited Lean declarations covered by a current replay receipt: 6
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

One concrete machine; the general statement for every general-purpose regime is conditional (COMP-C3e).

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C3d claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Studies/GenesisCompTM.lean`

- file: [fm/lean/Studies/GenesisCompTM.lean](../../../../../../lean4/GenesisCompTM.lean)
- sha256 (`bytes`): `5e02374ea98ced960a8d3deef1dd84f1b0d053ef00b268d66804af665e2dfe5c`
- cited in: node.lean, node.source, record TFQ-1294
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisCompTM`): recorded sha256 `5e02374ea98ced960a8d3deef1dd84f1b0d053ef00b268d66804af665e2dfe5c` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisCompTM`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `runner_not_closed` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms runner_not_closed` |
| `runner_step` | yes | yes | yes | propext | `#print axioms runner_step` |
| `runner_unbounded` | yes | yes | yes | Quot.sound, propext | `#print axioms runner_unbounded` |
| `runner_unboundedSupply` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms runner_unboundedSupply` |

- counts toward the grade: yes

### Lean: `fm/lean/Studies/GenesisComputation.lean`

- file: [fm/lean/Studies/GenesisComputation.lean](../../../../../../lean4/GenesisComputation.lean)
- sha256 (`bytes`): `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994`
- cited in: node.lean, record TFQ-1294
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisComputation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `closed_bounds_reach` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms closed_bounds_reach` |
| `not_closed_of_unbounded` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms not_closed_of_unbounded` |

- counts toward the grade: yes

### Rust: `code/rust/src/wdp/genesis_tm.rs`

- file: [code/rust/src/wdp/genesis_tm.rs](../../../../../../code/rust/src/wdp/genesis_tm.rs)
- sha256 (`bytes`): `5ac31a360716dd646e3aa897a7a1fe2e73d74246e262aa4bc93fd9e8df720cb4`
- cited in: node.rust, record TFQ-1294
- check: `cd code/rust && cargo test -p tfqm_wdp right_runner_is_refused_by_every_bounded_decider`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `right_runner` (rust_symbol) | yes | yes | yes | - | - |
| `right_runner_is_refused_by_every_bounded_decider` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp right_runner_is_refused_by_every_bounded_decider` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md`

- file: [dag/derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md](../../../../../../dag/derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md)
- sha256 (`lf-normalised`): `7cf41a6fea30b50a859c4a9d7a660bc3e42f34204a78bfd8056e66ac336448bb`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1294
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C3-RUNNER-NEEDS-BLANKS` `DERIVED_LEAN`: [COMP-C3-VERDICT-SOUND](COMP-C3-VERDICT-SOUND.md) (PROVED_LEAN), [COMP-C5-TM0-STEP-SIMULATION](COMP-C5-TM0-STEP-SIMULATION.md) (PROVED_LEAN)

Outgoing (1):

- `APP-R-COMP-C3-NO-FIXED-BOUND` `CONDITIONAL_ON_IMPORT`: [COMP-C3-NO-FIXED-BOUND](COMP-C3-NO-FIXED-BOUND.md) (CONDITIONAL)
