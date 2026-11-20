# PGW-CONTEXT-FIDELITY

Stage: [PREGENESIS](../stages/PREGENESIS.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A trace that starts from a declared context s′ and takes steps valid relative to s′ need not be valid relative to the actual replayed state s ≠ s′: ValidTrace(τ | s′) does not imply ValidTrace(τ | s). Trial 2's Result 15 is the example, with internally consistent reasoning from the stale premise s′ = {\<\>} after Prompt 12 had designated \<a\> as current. A sound execution contract therefore accepts a context binding C(s′) only when s′ = Replay(H). The analysis calls this a clean theorem target and gives no proof. The Prompt 17 contrast fits it: a truncated window answered Verified and the full replay Retracted, each right for the history it received, which the appended analysis calls an information boundary rather than a reasoning failure.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 18
- distinct cited Lean declarations covered by a current replay receipt: 14
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The two-value carrier is not the sealed Genesis event grammar, and ValidTrace here is not the Rust certifies predicate. Trial 2 Result 15, Prompt 12, and the Prompt 17 window are not instantiated. A general trace semantics for arbitrary regimes stays open.

## Source status

v1 Derivation 5 (clean theorem target, no proof); 000_oepregen 03_results_and_arguments.md section 7 (statement 7)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/PregenesisContextFidelity.lean`

- file: [lean4/PregenesisContextFidelity.lean](../../../../../../lean4/PregenesisContextFidelity.lean)
- sha256 (`bytes`): `1014a0c4622f95bfac19d876c5f31a22e13f26868d3763867d8a429a29d6afac`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_pgw-context-fidelity_lean_replay.json (PregenesisContextFidelity), receipt dag/derivations/evidence/lean_receipts/pr_344_review_replay.json (PregenesisContextFidelity), record TFQ-0427
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-context-fidelity_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-context-fidelity_lean_replay.json) (module `PregenesisContextFidelity`): recorded sha256 `1014a0c4622f95bfac19d876c5f31a22e13f26868d3763867d8a429a29d6afac` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_344_review_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_344_review_replay.json) (module `PregenesisContextFidelity`): recorded sha256 `1014a0c4622f95bfac19d876c5f31a22e13f26868d3763867d8a429a29d6afac` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build PregenesisContextFidelity`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `PregenesisContextFidelity.acceptEqual_sound` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.acceptEqual_sound` |
| `PregenesisContextFidelity.answers_follow_received_history` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.answers_follow_received_history` |
| `PregenesisContextFidelity.equal_implies_sound` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.equal_implies_sound` |
| `PregenesisContextFidelity.full_retracted` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.full_retracted` |
| `PregenesisContextFidelity.history_count` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.history_count` |
| `PregenesisContextFidelity.replay_full` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.replay_full` |
| `PregenesisContextFidelity.replay_supply` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.replay_supply` |
| `PregenesisContextFidelity.separatingStep_invalid` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.separatingStep_invalid` |
| `PregenesisContextFidelity.separatingStep_valid` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.separatingStep_valid` |
| `PregenesisContextFidelity.sound_iff_only_replay` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms PregenesisContextFidelity.sound_iff_only_replay` |
| `PregenesisContextFidelity.sound_implies_equal` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms PregenesisContextFidelity.sound_implies_equal` |
| `PregenesisContextFidelity.stale_not_transferred` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.stale_not_transferred` |
| `PregenesisContextFidelity.truncated_verified` | yes | yes | yes | propext | `#print axioms PregenesisContextFidelity.truncated_verified` |
| `PregenesisContextFidelity.unequal_pair_count` | yes | yes | yes | none | `#print axioms PregenesisContextFidelity.unequal_pair_count` |
| `answers_follow_received_history` | yes | yes | yes | propext | `#print axioms answers_follow_received_history` |
| `sound_iff_only_replay` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms sound_iff_only_replay` |
| `stale_not_transferred` | yes | yes | yes | propext | `#print axioms stale_not_transferred` |

- counts toward the grade: yes

### Rust: `atlas/finite_obstruction_calculus/genesis/code/rust/src/certification.rs`

- file: `atlas/finite_obstruction_calculus/genesis/code/rust/src/certification.rs`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.rust, record TFQ-0427
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/genesis/code/derivation/model.py`

- file: `atlas/finite_obstruction_calculus/genesis/code/derivation/model.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0427
- counts toward the grade: no

### Python: `dag/derivations/01_pregenesis/checks/pgw-context-fidelity.py`

- file: [dag/derivations/01_pregenesis/checks/pgw-context-fidelity.py](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/checks/pgw-context-fidelity.py.txt)
- sha256 (`bytes`): `9c56da423942d7e391c2559cf558f7d09d6723306dce7657f80ddd4c0e960009`
- cited in: record TFQ-0427

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `main` (python_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/01_pregenesis/tfq_0427_context_fidelity.md`

- file: [dag/derivations/01_pregenesis/tfq_0427_context_fidelity.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/tfq_0427_context_fidelity.md)
- sha256 (`lf-normalised`): `725ecafd3c08f736d9f699b93b84dc1916b0173067b08f148996518fa99e169b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0427
- counts toward the grade: no

### Documents and data: `education/1_pregenesis_empty_mark/sources/analysis_derivation_v1.md`

- file: `education/1_pregenesis_empty_mark/sources/analysis_derivation_v1.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:1713d12cc07cce5f295bb69922c49e278be2277c31d4fecee6b41ecb87d639bb:127-134`
- `external:sha256:2e49c338376d7a78a6a89cdd340c9b3c351c485c20d4127e3c455b3fb1570428:120-130`

## Routes

Incoming (1):

- `PGW-R-CONTEXT-FIDELITY` `GAP_NO_DERIVATION`: [PGW-REPLAY-NECESSITY](PGW-REPLAY-NECESSITY.md) (PROVED_LEAN)

Outgoing (0):

