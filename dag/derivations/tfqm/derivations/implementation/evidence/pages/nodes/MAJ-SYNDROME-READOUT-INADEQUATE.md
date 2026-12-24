# MAJ-SYNDROME-READOUT-INADEQUATE

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the 2x2 tetron torus the column and row logical representatives are distinct cochains with equal zero syndrome d1 w, so the readout M(w) = d1 w is DETECTOR_INADEQUATE for them.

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

Fixed instance; the adequacy of a syndrome-plus-class readout is asserted, not computed.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-COMP-SYNDROME-READOUT claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs`

- file: [code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/majorana/tests/majorana_syndrome_readout.rs)
- sha256 (`bytes`): `06a85fe60ecee29d84076252b3585e9955a363b81ad21de4ccf761b902bd2316`
- cited in: node.rust, record TFQ-1164
- check: `cd code/rust && cargo test -p theory_of_finite_qm --test majorana_syndrome_readout syndrome_readout_is_detector_inadequate_on_the_2x2_torus`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `syndrome_readout_is_detector_inadequate_on_the_2x2_torus` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm --test majorana_syndrome_readout syndrome_readout_is_detector_inadequate_on_the_2x2_torus` |

- counts toward the grade: yes

### Documents and data: `atlas/archive/papers/core/majorana/the_majorana_problem.md`

- file: [atlas/archive/papers/core/majorana/the_majorana_problem.md](../../../../../../atlas/archive/papers/core/majorana/the_majorana_problem.md)
- sha256 (`lf-normalised`): `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md`

- file: [dag/derivations/28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md](../../../../../../28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md)
- sha256 (`lf-normalised`): `b0301fbaba4ae5a48277166b1526400f1202de539cce43fb35dcaaf6bedccf38`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1164
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-SYNDROME-READOUT-INADEQUATE` `COMPUTED`: [MAJ-DETECTOR-INADEQUATE](MAJ-DETECTOR-INADEQUATE.md) (DEFINITION), [MAJ-TETRON-BETTI-COMPUTED](MAJ-TETRON-BETTI-COMPUTED.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

