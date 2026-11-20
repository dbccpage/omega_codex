# FSP-FREE-TRIANGLE-REPRESENTATION

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the 3-site spinless triangle, t = 1, U = 0, two fermions, beta = 2 and three Euler slices, the occupation-basis expansion has 27 paths, 6 negative of weight 8/27 and positive weights in {4/9, 1}, so no equal-weight pairing exists there; in the one-body eigenbasis H is diagonal with E in {-1, -1, 2} and Z = 2e^2 + e^-4.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 2
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Frustration alone does not imply disjoint weight spectra or hardness (ledger GIN-C4, INV-DISJOINT-SPEC); the general Lean lemma covers only the step from disjoint spectra to no weight-preserving sign-reversing involution.

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-025 claims PROVED_LEAN; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

- file: [atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean](../../../../../../atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean)
- sha256 (`bytes`): `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd`
- cited in: node.lean, record TFQ-1191
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_fermion_sign.json) (module `papers.core.fsp.lean4.FrustratedSpectrumObstruction`): recorded sha256 `85c88263bbce28035a35b9282b747a7e97959c514a66c3c49fa770d5db49f6cd` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains atlas/archive/papers/core/fsp/lean4/FrustratedSpectrumObstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `disjoint_pair_residual_nonzero` | yes | yes | yes | Quot.sound, propext | `#print axioms disjoint_pair_residual_nonzero` |
| `disjoint_spectra_obstructs_involution` | yes | yes | yes | none | `#print axioms disjoint_spectra_obstructs_involution` |

- counts toward the grade: yes

### Rust: `code/rust/tests/fsp_euler_paths.rs`

- file: [code/rust/tests/fsp_euler_paths.rs](../../../../../../code/rust/tests/fsp_euler_paths.rs)
- sha256 (`bytes`): `d5ae9ab016d0ae8d3bc9d139ab844b8a6ab882922a41133699d569b8957db8dd`
- cited in: node.rust, record TFQ-1191
- check: `cd code/rust && cargo test -p theory_of_finite_qm --test fsp_euler_paths free_triangle_has_six_unpairable_negative_paths`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `free_triangle_has_six_unpairable_negative_paths` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm --test fsp_euler_paths free_triangle_has_six_unpairable_negative_paths` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md`

- file: [atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md](../../../../../../atlas/archive/papers/core/fsp/the_problem_of_the_fermion_sign.md)
- sha256 (`lf-normalised`): `5f5dfaa7a3794d1fee0299865df221b6db1c14ebf6f3925b1729e784a28e3194`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/fsp/theory_of_finite_fsp.md`

- file: [atlas/archive/papers/core/fsp/theory_of_finite_fsp.md](../../../../../../atlas/archive/papers/core/fsp/theory_of_finite_fsp.md)
- sha256 (`lf-normalised`): `7945c7b1530510f48a0acc7c484332febe5003b2f99b1e2755f4706d224b330f`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md`

- file: [dag/derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md](../../../../../../dag/derivations/26_fsp/tfq_1191_fsp_free_triangle_representation.md)
- sha256 (`lf-normalised`): `7ee935442034b20fc42963ae9edd42b92b62c94e0949ece2d713378590ec39b2`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1191
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-FSP-FREE-TRIANGLE-REPRESENTATION` `COMPUTED`: [FSP-SIGNED-HOPPING-PATH-SERIES](FSP-SIGNED-HOPPING-PATH-SERIES.md) (PROVED_PROSE), [FSP-CAR-EXTERIOR-FOCK](FSP-CAR-EXTERIOR-FOCK.md) (PROVED_PROSE)

Outgoing (2):

- `APP-R-FSP-MASTER-DICHOTOMY-REFUTED` `DERIVED_PROSE`: [FSP-MASTER-DICHOTOMY-REFUTED](FSP-MASTER-DICHOTOMY-REFUTED.md) (REFUTED)
- `APP-R-FSP-TROYER-WIESE-REDUCTION` `CONDITIONAL_ON_IMPORT`: [FSP-TROYER-WIESE-REDUCTION](FSP-TROYER-WIESE-REDUCTION.md) (IMPORTED_ASSUMPTION)
