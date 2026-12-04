# COMP-C2-CONTEXT-COUNTS-CHECKED

Stage: [COMPUTATION](../stages/COMPUTATION.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For 2 data and arity 3 there are 19 = 3^3 - 2^3 contexts with a hole and 12 = 3*2^2 with exactly one hole (decide); Rust enumerates n from 0 to 4 and a from 1 to 5, Python n from 0 to 3 and a from 1 to 4, and both match (n+1)^a - n^a and a*n^(a-1).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Finite ranges only; the general formula is the trunk record TFQ-0436.

## Source status

dag/derivations/29_computation/genesis_to_universal_computation.md record COMP-C2d claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Studies/GenesisComputation.lean`

- file: [fm/lean/Studies/GenesisComputation.lean](../../../../../../lean4/GenesisComputation.lean)
- sha256 (`bytes`): `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994`
- cited in: node.lean, node.source, record TFQ-1289
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-context-decision-procedure_lean_replay.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_computation.json) (module `GenesisComputation`): recorded sha256 `f7d47a38eba64f3ec82570efa952824487575f76305877a4acf0e15165657994` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisComputation`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `allCtxs` | yes | yes | yes | none | `#print axioms allCtxs` |
| `genesis_context_count_n2_a3` | yes | yes | yes | none | `#print axioms genesis_context_count_n2_a3` |
| `genesis_one_hole_count_n2_a3` | yes | yes | yes | none | `#print axioms genesis_one_hole_count_n2_a3` |

- counts toward the grade: yes

### Rust: `code/rust/src/wdp/genesis_tm.rs`

- file: [code/rust/src/wdp/genesis_tm.rs](../../../../../../code/rust/src/wdp/genesis_tm.rs)
- sha256 (`bytes`): `5ac31a360716dd646e3aa897a7a1fe2e73d74246e262aa4bc93fd9e8df720cb4`
- cited in: node.rust, record TFQ-1289
- check: `cd code/rust && cargo test -p tfqm_wdp context_count_formula_and_one_hole_splits`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `context_count_formula_and_one_hole_splits` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_wdp context_count_formula_and_one_hole_splits` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/genesis_to_universal_computation.md`

- file: [dag/derivations/29_computation/genesis_to_universal_computation.md](../../../../../../dag/derivations/29_computation/genesis_to_universal_computation.md)
- sha256 (`lf-normalised`): `169f6c039bf32feb2861178b7cd6ebf5b97e3e55734a5d473f8ad52a9fef8616`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md`

- file: [dag/derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md](../../../../../../dag/derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md)
- sha256 (`lf-normalised`): `320e5d595ced7a181539669fd72bcdfc2aad26515944666750a7a06e9416e818`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1289
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-COMP-C2-CONTEXT-COUNTS-CHECKED` `COMPUTED`: [COMP-C2-ONE-HOLE-CONTEXTS](COMP-C2-ONE-HOLE-CONTEXTS.md) (PROVED_LEAN), [PGW-CONTEXT-COUNT-FORMULA](PGW-CONTEXT-COUNT-FORMULA.md) (PROVED_LEAN)

Outgoing (0):

