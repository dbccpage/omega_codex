# PGW-PRUNING-LEMMAS-COST-TWO

Stage: [GENESIS](../stages/GENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A separation witness never inhabits a uniformly ruled form, so shrinking the final rule set preserves every separation (separable_of_subrules). With the item-level bridge applyDelta_dropRules, a delta containing a uniform-rule item is never minimal: dropping its rule items leaves a valid, strictly shorter delta with the same new-form arity sum (rule_item_never_minimal). The mention lemma shows that appending instances that mention neither datum of a pair leaves that pair's collapse unchanged (collapsed_append_unmentioning), and under the well-formedness conjuncts a fresh unreferenced datum or form leaves the collapse of every existing pair unchanged (collapsed_fresh_datum, collapsed_fresh_form).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 5
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The three irrelevance inputs and the rule bridge are theorems, but the enclosing claim that the pruned cost-2 enumeration contains every minimum (CL-PRUNE-STRUCTURAL) stays a bounded theorem on computational evidence over the declared grammar slice.

## Source status

genesis_source.txt section 8.3 \[theorem\] (R1-R4) with CL-PRUNE-STRUCTURAL \[bounded theorem\]; Progress, RuleBridge, Mention .lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/GenesisDerivation/Derivation/Mention.lean`

- file: [lean4/Imported/GenesisDerivation/Derivation/Mention.lean](../../../../../../lean4/Imported/GenesisDerivation/Derivation/Mention.lean)
- sha256 (`bytes`): `8e8e765b632df333664a8d198f169ce7234aa5e91500cde0ed3fc4a05fc8e351`
- cited in: node.lean, node.source, record TFQ-0446
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.Derivation.Mention`): recorded sha256 `8e8e765b632df333664a8d198f169ce7234aa5e91500cde0ed3fc4a05fc8e351` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/Derivation/Mention.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `collapsed_append_unmentioning` | yes | yes | yes | Quot.sound, propext | `#print axioms collapsed_append_unmentioning` |
| `collapsed_fresh_datum` | yes | yes | yes | Quot.sound, propext | `#print axioms collapsed_fresh_datum` |
| `collapsed_fresh_form` | yes | yes | yes | propext | `#print axioms collapsed_fresh_form` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisDerivation/Derivation/Progress.lean`

- file: [lean4/Imported/GenesisDerivation/Derivation/Progress.lean](../../../../../../lean4/Imported/GenesisDerivation/Derivation/Progress.lean)
- sha256 (`bytes`): `0688f47a6b5ec1274e54a5bd595e6bc32ab8706df96000e4531f8adb3cefbdda`
- cited in: node.lean, record TFQ-0446
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.Derivation.Progress`): recorded sha256 `0688f47a6b5ec1274e54a5bd595e6bc32ab8706df96000e4531f8adb3cefbdda` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/Derivation/Progress.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `separable_of_subrules` | yes | yes | yes | propext | `#print axioms separable_of_subrules` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean`

- file: [lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean](../../../../../../lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean)
- sha256 (`bytes`): `3c7cf77b34ed5617509b2be2d5c48a73555b5381c107cb12e992cd8d16e6fdc1`
- cited in: node.lean, record TFQ-0446
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisDerivation.Derivation.RuleBridge`): recorded sha256 `3c7cf77b34ed5617509b2be2d5c48a73555b5381c107cb12e992cd8d16e6fdc1` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisDerivation/Derivation/RuleBridge.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `rule_item_never_minimal` | yes | yes | yes | propext | `#print axioms rule_item_never_minimal` |

- counts toward the grade: yes

### Rust: `atlas/finite_obstruction_calculus/genesis/code/rust/src/enumeration.rs`

- file: `atlas/finite_obstruction_calculus/genesis/code/rust/src/enumeration.rs`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.rust, record TFQ-0446
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/genesis/code/derivation/candidates.py`

- file: `atlas/finite_obstruction_calculus/genesis/code/derivation/candidates.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0446
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt`

- file: `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0446_pruning_lemmas_cost_two.md`

- file: [dag/derivations/02_genesis/tfq_0446_pruning_lemmas_cost_two.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0446_pruning_lemmas_cost_two.md)
- sha256 (`lf-normalised`): `edec5e6ad6801b62181af8868ac676fd6553f3393ad25a4bd9fd067b31a94f1a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0446
- counts toward the grade: no

## Routes

Incoming (1):

- `PGW-R-PRUNING-LEMMAS-COST-TWO` `DERIVED_LEAN`: [PGW-RESPONSE-EXISTENCE-MARK-PROGRESS](PGW-RESPONSE-EXISTENCE-MARK-PROGRESS.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-BRANCH-TREES-AND-ROLES` `COMPUTED`: [PGW-BRANCH-TREES-AND-ROLES](PGW-BRANCH-TREES-AND-ROLES.md) (COMPUTATIONALLY_CHECKED)
