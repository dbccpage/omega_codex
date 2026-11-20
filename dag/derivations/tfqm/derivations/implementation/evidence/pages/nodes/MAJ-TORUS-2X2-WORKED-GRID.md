# MAJ-TORUS-2X2-WORKED-GRID

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the 2x2 periodic grid (V = 4, E = 8, F = 4) rank d0 = rank d1 = 3 and dim H1 = 2; the two declared logical cycles are ClosedResidual, a single edge is OpenObstruction, and a d0 column is Exact.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 5
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Fixed instance only; it does not establish the classification on other grids.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-EX-TORUS-2X2 claims PROVED_PROSE; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/engine/engine_majorana/src/complexes.rs`

- file: [code/rust/src/engine/engine_majorana/src/complexes.rs](../../../../../../code/rust/src/engine/engine_majorana/src/complexes.rs)
- sha256 (`bytes`): `e782a38ebbec27058a19984db45f1607b76f1b52ead728a922fd5e1b1565a4b0`
- cited in: node.rust, record TFQ-1145
- check: `cd code/rust && cargo test -p theory_of_finite_qm play_surface_torus_logical_closed_residual`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `play_surface_torus_logical_closed_residual` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm play_surface_torus_logical_closed_residual` |
| `surface_grid_2x2_torus` (rust_symbol) | yes | yes | yes | - | - |
| `torus_logical_x_example` (rust_symbol) | yes | yes | yes | - | - |
| `torus_logical_z_example` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/src/engine/engine_majorana/src/tetron.rs`

- file: [code/rust/src/engine/engine_majorana/src/tetron.rs](../../../../../../code/rust/src/engine/engine_majorana/src/tetron.rs)
- sha256 (`bytes`): `bb29f3abadc10d9a12f6c1a22281cbef6a60c29856d9ecbb824f830c5f54ae3f`
- cited in: node.rust, record TFQ-1145
- check: `cd code/rust && cargo test -p theory_of_finite_qm tetron_lattice_scaling_benchmark_up_to_8x8`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `tetron_lattice_scaling_benchmark_up_to_8x8` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm tetron_lattice_scaling_benchmark_up_to_8x8` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md`

- file: [dag/derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md](../../../../../../dag/derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md)
- sha256 (`lf-normalised`): `78c2e1e0b72784f7abce372e85cba96711e90647641f10c5243ba178aeb5ae29`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1145
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-TORUS-2X2-WORKED-GRID` `COMPUTED`: [MAJ-TRICHOTOMY-EXHAUSTIVE](MAJ-TRICHOTOMY-EXHAUSTIVE.md) (PROVED_PROSE)

Outgoing (1):

- `APP-R-MAJ-LGGR-TORUS-INSTANCE` `COMPUTED`: [MAJ-LGGR-TORUS-INSTANCE](MAJ-LGGR-TORUS-INSTANCE.md) (COMPUTATIONALLY_CHECKED)
