# MAJ-TETRON-ARRAY-CARRIER

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `DEFINITION`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A rows x cols tetron array takes MZM sites as vertices on a (rows or rows+1) x (cols or cols+1) grid, nearest-neighbour channels as edges and the rows x cols islands as 2-cells, with no wrap (disk), column wrap (cylinder) or both wraps (torus).

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

A tetron here is a 2-cell of a declared combinatorial carrier under an idealized corner-shared layout, not a superconducting island.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-DEF-TETRON-CARRIER claims DEFINITION; audited status DEFINITION

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_majorana/src/tetron.rs`

- file: [code/rust/src/engine/engine_majorana/src/tetron.rs](../../../../../../code/rust/src/engine/engine_majorana/src/tetron.rs)
- sha256 (`bytes`): `bb29f3abadc10d9a12f6c1a22281cbef6a60c29856d9ecbb824f830c5f54ae3f`
- cited in: node.rust, record TFQ-1151

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Topology` (rust_symbol) | yes | yes | yes | - | - |
| `build_tetron_array` (rust_symbol) | yes | yes | yes | - | - |
| `logical_class_representative` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1151_maj_tetron_array_carrier.md`

- file: [dag/derivations/28_majorana/tfq_1151_maj_tetron_array_carrier.md](../../../../../../dag/derivations/28_majorana/tfq_1151_maj_tetron_array_carrier.md)
- sha256 (`lf-normalised`): `ace479b257dc2e45493c44ffeced9e02568cf232514e364ad20b9324fcd15078`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1151
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TETRON-ARRAY-CARRIER` `DERIVED_PROSE`: [MAJ-F2-PARITY-SCHEDULE](MAJ-F2-PARITY-SCHEDULE.md) (DEFINITION), [MAJ-SURFACE-SHADOW-FENCE](MAJ-SURFACE-SHADOW-FENCE.md) (DEFINITION)

Outgoing (2):

- `APP-R-MAJ-LEGACY-CARRIER-RETRACTION` `CONDITIONAL_ON_IMPORT`: [MAJ-LEGACY-CARRIER-RETRACTION](MAJ-LEGACY-CARRIER-RETRACTION.md) (CONDITIONAL)
- `APP-R-MAJ-TETRON-BETTI-COMPUTED` `COMPUTED`: [MAJ-TETRON-BETTI-COMPUTED](MAJ-TETRON-BETTI-COMPUTED.md) (COMPUTATIONALLY_CHECKED)
