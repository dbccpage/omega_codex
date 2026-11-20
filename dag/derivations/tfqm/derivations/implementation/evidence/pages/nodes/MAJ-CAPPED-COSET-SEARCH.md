# MAJ-CAPPED-COSET-SEARCH

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> When 2^rank(d0) exceeds the declared budget the Gray-code search stops, returns the lightest weight found with exact = False, and the Rust terminal drops from TypedHarmonic to ClosedResidual; checked on the 3x4 torus (budget 4, capped weight \>= exact weight) and the 4x4 torus (budget 16).

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Fixed instances; the upper-bound property of any searched representative is immediate from the definition of the minimum.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-COMP-BUDGET-CAP claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_majorana/src/classify.rs`

- file: [code/rust/src/engine/engine_majorana/src/classify.rs](../../../../../../code/rust/src/engine/engine_majorana/src/classify.rs)
- sha256 (`bytes`): `2d7ac19d38f8047fe052d3bc7923a52b445c7b8b23858a61178c88f97ec49fc3`
- cited in: node.rust, record TFQ-1159
- check: `cd code/rust && cargo test -p theory_of_finite_qm capped_search_falls_back_and_never_claims_exactness`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `capped_search_falls_back_and_never_claims_exactness` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm capped_search_falls_back_and_never_claims_exactness` |
| `classify` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem_change_log.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem_change_log.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem_change_log.md)
- sha256 (`lf-normalised`): `b09f10f3d19bcfcea3bde32cf2c4e055a2ba3d7274941c7904dafe730d38ad04`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1159_maj_capped_coset_search.md`

- file: [dag/derivations/28_majorana/tfq_1159_maj_capped_coset_search.md](../../../../../../dag/derivations/28_majorana/tfq_1159_maj_capped_coset_search.md)
- sha256 (`lf-normalised`): `d59feedfd395d39b16e4468a3452f37924791483d591b44a91f1101d34f88217`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1159
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-CAPPED-COSET-SEARCH` `COMPUTED`: [MAJ-PHI1-SYNDROME-DECODING](MAJ-PHI1-SYNDROME-DECODING.md) (CONDITIONAL)

Outgoing (2):

- `APP-R-MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING` `GAP_NO_DERIVATION`: [MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING](MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING.md) (OPEN)
- `APP-R-MAJ-TORUS-6X6-BENCHMARK` `COMPUTED`: [MAJ-TORUS-6X6-BENCHMARK](MAJ-TORUS-6X6-BENCHMARK.md) (COMPUTATIONALLY_CHECKED)
