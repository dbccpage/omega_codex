# MAJ-OPEN-DISTANCE-FAMILY

Stage: [MAJORANA](../stages/MAJORANA.md). Status: `OPEN`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For all sizes the torus distance is min(rows, cols), the cylinder distance is rows + 1, and the diagonal class weight is rows + cols.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Prove the distance formulas (e.g. by a cut argument on the dual grid); the source gives a one-sentence traversal argument for additivity only.

## Source status

atlas/archive/papers/core/majorana/the_majorana_problem.md record MAJ-CLAIM-DISTANCE-FAMILY claims PROVED_PROSE; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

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

### Documents and data: `dag/derivations/28_majorana/tfq_1156_maj_open_distance_family.md`

- file: [dag/derivations/28_majorana/tfq_1156_maj_open_distance_family.md](../../../../../../dag/derivations/28_majorana/tfq_1156_maj_open_distance_family.md)
- sha256 (`lf-normalised`): `b281c89d72e9edc55aa7b21eea5eba6fa50f87bf18abfd6a6a664113df73645e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1156
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-MAJ-OPEN-DISTANCE-FAMILY` `GAP_NO_DERIVATION`: [MAJ-TORUS-3X4-COSET-WEIGHTS](MAJ-TORUS-3X4-COSET-WEIGHTS.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):

