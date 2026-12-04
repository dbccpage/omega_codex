# FSP-DISCRETE-WDW-CONSTRAINT

Stage: [FERMION_SIGN](../stages/FERMION_SIGN.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Claimed: a discrete Wheeler-DeWitt operator H_perp on spatial triangulations is nonnegative and acts as a projection on diffeomorphism-invariant states; no such operator is constructed here, and the DeWitt supermetric of the continuum constraint is indefinite.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 6
- cited Lean, Rust or Python symbols found in their in-repo files: 15
- distinct cited Lean declarations covered by a current replay receipt: 15
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

This is a declared finite-dimensional integer model; its set of integer triples is infinite. It constructs no discrete Wheeler-DeWitt operator, triangulation dynamics, diffeomorphism action, physical state space or continuum limit. Its counterexample concerns an inference from symmetry and a nonzero kernel to positivity or idempotence, not a specified gravitational model. Original target retained as an obligation: Claimed: a discrete Wheeler-DeWitt operator H_perp on spatial triangulations is nonnegative and acts as a projection on diffeomorphism-invariant states; no such operator is constructed here, and the DeWitt supermetric of the continuum constraint is indefinite. Prior boundary: Construct H_perp on a declared finite state space and determine its spectrum; the manuscript separates the constraint H_perp Psi = 0 from thermal Hamiltonians (Section 2.5).

## Source status

atlas/archive/papers/core/fsp/theory_of_finite_fsp.jsonl record FSP-DERIV-049 claims PROVED_LEAN; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/LinearAlgebra/ConstraintKernelProjector.lean`

- file: [fm/lean/Math/LinearAlgebra/ConstraintKernelProjector.lean](../../../../../../lean4/ConstraintKernelProjector.lean)
- sha256 (`bytes`): `daaa910962480e0e1fd97c617f31826c9994bda13618c6e195abee5b7ad3c31f`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json (ConstraintKernelProjector), record TFQ-1213
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json) (module `ConstraintKernelProjector`): recorded sha256 `daaa910962480e0e1fd97c617f31826c9994bda13618c6e195abee5b7ad3c31f` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ConstraintKernelProjector`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ConstraintKernelProjector.Vec` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.Vec` |
| `ConstraintKernelProjector.constraint` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.constraint` |
| `ConstraintKernelProjector.constraint_is_indefinite` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.constraint_is_indefinite` |
| `ConstraintKernelProjector.constraint_is_not_projector` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.constraint_is_not_projector` |
| `ConstraintKernelProjector.constraint_symmetric` | yes | yes | yes | Quot.sound, propext | `#print axioms ConstraintKernelProjector.constraint_symmetric` |
| `ConstraintKernelProjector.dot` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.dot` |
| `ConstraintKernelProjector.kernel_characterization` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ConstraintKernelProjector.kernel_characterization` |
| `ConstraintKernelProjector.nontrivial_kernel` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.nontrivial_kernel` |
| `ConstraintKernelProjector.project` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.project` |
| `ConstraintKernelProjector.projected_vector_satisfies_constraint` | yes | yes | yes | propext | `#print axioms ConstraintKernelProjector.projected_vector_satisfies_constraint` |
| `ConstraintKernelProjector.projection_residual_orthogonal_to_kernel` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ConstraintKernelProjector.projection_residual_orthogonal_to_kernel` |
| `ConstraintKernelProjector.projector_fixes_exactly_kernel` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ConstraintKernelProjector.projector_fixes_exactly_kernel` |
| `ConstraintKernelProjector.projector_idempotent` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.projector_idempotent` |
| `ConstraintKernelProjector.subtract` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.subtract` |
| `ConstraintKernelProjector.zero` | yes | yes | yes | none | `#print axioms ConstraintKernelProjector.zero` |

- counts toward the grade: yes

### Python: `dag/derivations/26_fsp/checks/fsp-discrete-wdw-constraint.py`

- file: [dag/derivations/26_fsp/checks/fsp-discrete-wdw-constraint.py](../../../../../../dag/derivations/26_fsp/checks/fsp-discrete-wdw-constraint.py)
- sha256 (`bytes`): `a29e2ceebb8d280f0fcddd369f9303ecfb45f3838adb3837082f48ffbf45a251`
- cited in: record TFQ-1213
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

### Documents and data: `dag/derivations/26_fsp/tfq_1213_fsp_discrete_wdw_constraint.md`

- file: [dag/derivations/26_fsp/tfq_1213_fsp_discrete_wdw_constraint.md](../../../../../../dag/derivations/26_fsp/tfq_1213_fsp_discrete_wdw_constraint.md)
- sha256 (`lf-normalised`): `542cd32a9c960e1484c8345dbe31f31c0d73721c59a26f7d6d9b47b64c5c6aa3`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1213
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_fsp-discrete-wdw-constraint_lean_replay.json)
- sha256 (`lf-normalised`): `43e65d97929a195375db01b327681beafd07b6e466261ac2d8fb59233be7ea4b`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/fsp-discrete-wdw-constraint.md`

- file: [dag/derivations/independent/fsp-discrete-wdw-constraint.md](../../../../../../dag/derivations/independent/fsp-discrete-wdw-constraint.md)
- sha256 (`lf-normalised`): `18c25ad45f8db091cb4b1e00c5488225d2c7fcb1d98d7c579ff61e916bdf5e31`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-FSP-DISCRETE-WDW-CONSTRAINT` `GAP_NO_DERIVATION`: [FSP-REGGE-DEFICIT-ACTION](FSP-REGGE-DEFICIT-ACTION.md) (IMPORTED_ASSUMPTION)

Outgoing (1):

- `APP-R-FSP-CDT-FOLIATION-POSITIVITY` `GAP_NO_DERIVATION`: [FSP-CDT-FOLIATION-POSITIVITY](FSP-CDT-FOLIATION-POSITIVITY.md) (OPEN)
