# MAJ-TORUS-6X6-BENCHMARK

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the 6x6 tetron torus (V = 36, E = 72, dim H1 = 2, rank d0 = 35) a weight-one residual classifies OpenObstruction within a 100 ms test bound in Rust and Python, and the full coset 2^35 exceeds the 2^20 search budget.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The body's 17 ms figure is not recorded in this checkout; the timed residual exits at the syndrome step, so the elimination step is not timed; timing is machine-dependent.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C16 claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1160
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `gaussian_elimination_cubic_bound` | yes | yes | yes | none | `#print axioms gaussian_elimination_cubic_bound` |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/classify.rs`

- file: [code/rust/src/engine/engine_majorana/src/classify.rs](../../../../../../code/rust/src/engine/engine_majorana/src/classify.rs)
- sha256 (`bytes`): `2d7ac19d38f8047fe052d3bc7923a52b445c7b8b23858a61178c88f97ec49fc3`
- cited in: node.rust, record TFQ-1160
- check: `cd code/rust && cargo test -p theory_of_finite_qm six_by_six_torus_weight_one_is_open_within_a_tenth_of_a_second`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `six_by_six_torus_weight_one_is_open_within_a_tenth_of_a_second` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm six_by_six_torus_weight_one_is_open_within_a_tenth_of_a_second` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem_claim_ledger.md)
- sha256 (`lf-normalised`): `c6a3554eb30108d6294ec0ab42952efacd3f5deff58b23b0bf69d061978ac914`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `code/rust/src/engine/engine_majorana/src/fixtures/tetron_lattice_scaling.json`

- file: [code/rust/src/engine/engine_majorana/src/fixtures/tetron_lattice_scaling.json](../../../../../../code/rust/src/engine/engine_majorana/src/fixtures/tetron_lattice_scaling.json)
- sha256 (`lf-normalised`): `7a565be0a73b25d8b1ba3b4d17e5f8fd9555594ee58fef4aa5bd9b6f05bf8581`
- cited in: node.rust, record TFQ-1160
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md`

- file: [dag/derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md](../../../../../../dag/derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md)
- sha256 (`lf-normalised`): `b5d6cbb992ca64753dd1b4e0285a7f2a924dea6e8c6ed89296ec25bf77c9c157`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1160
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TORUS-6X6-BENCHMARK` `COMPUTED`: [MAJ-TRICHOTOMY-ELIMINATION-DECISION](MAJ-TRICHOTOMY-ELIMINATION-DECISION.md) (PROVED_PROSE), [MAJ-CAPPED-COSET-SEARCH](MAJ-CAPPED-COSET-SEARCH.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

