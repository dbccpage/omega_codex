# MAJ-TORUS-3X4-COSET-WEIGHTS

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the 3x4 tetron torus (12 sites, 24 channels, 12 islands) exhaustive Gray-code coset search gives Phi1 = 3 for the column class, 4 for the row class and 7 for their sum, all ClosedResidual, so the distance of that instance is 3.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 4
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Fixed instance only; additivity and d = min(rows, cols) for other sizes are MAJ-CLAIM-DISTANCE-FAMILY.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-C14 claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

- file: [atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean](../../../../../../atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean)
- sha256 (`bytes`): `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071`
- cited in: node.lean, record TFQ-1155
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_majorana.json) (module `papers.core.majorana.lean4.MajoranaCore`): recorded sha256 `10e0d2ffb73e63771564891d2ced8c72798f1c36c9adb82afdd574d86ad0d071` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/majorana/lean4/MajoranaCore.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `toric_distance_3x4` | yes | yes | yes | none | `#print axioms toric_distance_3x4` |
| `torus_3x4_additive_weight` | yes | yes | yes | none | `#print axioms torus_3x4_additive_weight` |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/tetron.rs`

- file: [code/rust/src/engine/engine_majorana/src/tetron.rs](../../../../../../code/rust/src/engine/engine_majorana/src/tetron.rs)
- sha256 (`bytes`): `bb29f3abadc10d9a12f6c1a22281cbef6a60c29856d9ecbb824f830c5f54ae3f`
- cited in: node.rust, record TFQ-1155

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `logical_generators_are_closed` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm logical_generators_are_closed` |
| `logical_generators_have_the_expected_weight` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm logical_generators_have_the_expected_weight` |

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

### Documents and data: `dag/derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md`

- file: [dag/derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md](../../../../../../dag/derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md)
- sha256 (`lf-normalised`): `a7c5e922618e0538348383b933f6c16ba712b25f2533782583d5c283eeecf0dc`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1155
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TORUS-3X4-COSET-WEIGHTS` `COMPUTED`: [MAJ-TETRON-BETTI-COMPUTED](MAJ-TETRON-BETTI-COMPUTED.md) (COMPUTATIONALLY_CHECKED), [MAJ-PHI1-HAMMING-COSET](MAJ-PHI1-HAMMING-COSET.md) (DEFINITION)

Outgoing (1):

- `APP-R-MAJ-OPEN-DISTANCE-FAMILY` `GAP_NO_DERIVATION`: [MAJ-OPEN-DISTANCE-FAMILY](MAJ-OPEN-DISTANCE-FAMILY.md) (OPEN)
