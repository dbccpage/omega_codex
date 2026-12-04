# COMP-C3-VERDICT-SOUND

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The three-valued verdict returns reachable only for a true Reach, returns unreachable only when the bounded search is closed so no longer path exists, and otherwise returns a witness step that leaves the bound; every Reach is a ReachB for some bound.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 10
- distinct cited Lean declarations covered by a current replay receipt: 7
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Soundness only; the verdict boundExceeded does not decide the unbounded question.

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C3b claims PROVED_LEAN; audited status PROVED_LEAN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Studies/GenesisComputation.lean`

- file: [fm/lean/Studies/GenesisComputation.lean](../../../../../../lean4/GenesisComputation.lean)
- sha256 (`bytes`): `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994`
- cited in: node.lean, node.source, record TFQ-1292
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisComputation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Reach.exists_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Reach.exists_bound` |
| `ReachB.reach` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ReachB.reach` |
| `closed_reach` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms closed_reach` |
| `reach_iff_reachB_of_closed` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms reach_iff_reachB_of_closed` |
| `verdict_boundExceeded_witness` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms verdict_boundExceeded_witness` |
| `verdict_reachable_sound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms verdict_reachable_sound` |
| `verdict_unreachable_sound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms verdict_unreachable_sound` |

- counts toward the grade: yes

### Rust: `code/rust/src/wdp/genesis_tm.rs`

- file: [code/rust/src/wdp/genesis_tm.rs](../../../../../../code/rust/src/wdp/genesis_tm.rs)
- sha256 (`bytes`): `5ac31a360716dd646e3aa897a7a1fe2e73d74246e262aa4bc93fd9e8df720cb4`
- cited in: node.rust, record TFQ-1292

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Verdict` (rust_symbol) | yes | yes | yes | - | - |
| `bounded_decider_reports_bound_exceeded` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp bounded_decider_reports_bound_exceeded` |
| `start_outside_bound_is_refused` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp start_outside_bound_is_refused` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md`

- file: [dag/derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md](../../../../../../dag/derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md)
- sha256 (`lf-normalised`): `0dc0abdd519e581ba162c512879e724f65df12c0a82b43394bd1974f996c5356`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1292
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C3-VERDICT-SOUND` `DERIVED_LEAN`: [COMP-C3-BOUNDED-REACH-DECIDABLE](COMP-C3-BOUNDED-REACH-DECIDABLE.md) (PROVED_LEAN)

Outgoing (1):

- `APP-R-COMP-C3-RUNNER-NEEDS-BLANKS` `DERIVED_LEAN`: [COMP-C3-RUNNER-NEEDS-BLANKS](COMP-C3-RUNNER-NEEDS-BLANKS.md) (PROVED_LEAN)
