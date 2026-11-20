# MAJ-PARITY-SECTOR-SPLIT-EXACT

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the exact 2-mode Fock carrier the parity operator restricts to 2-dimensional even and odd sectors, and restricting gamma_1 to a sector is refused because it mixes sectors.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Fixed 2-mode instance; the paper code's ParityAlgebraModel check is floating point.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-PARITY-SECTOR-EXACT claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_majorana/src/majorana_fock_algebra.rs`

- file: [code/rust/src/engine/engine_majorana/src/majorana_fock_algebra.rs](../../../../../../code/rust/src/engine/engine_majorana/src/majorana_fock_algebra.rs)
- sha256 (`bytes`): `9717b9272ca002c9fb5f56676eafc08356cc0816a22c8dbce73c827aa747a9ec`
- cited in: node.rust, record TFQ-1174
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_sector_restriction_and_refusals`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `test_sector_restriction_and_refusals` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_sector_restriction_and_refusals` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md`

- file: [dag/derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md](../../../../../../dag/derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md)
- sha256 (`lf-normalised`): `86702d580eaeaf848efadb4b3d8bdca9fa36366ac16537c267926243e864109e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1174
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-PARITY-SECTOR-SPLIT-EXACT` `COMPUTED`: [MAJ-PARITY-OBSERVABLE-FENCE](MAJ-PARITY-OBSERVABLE-FENCE.md) (DEFINITION)

Outgoing (0):

