# PGW-WDP-ADDITIVE-TENSOR-COMPLETION

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Finite alternatives on a declared generator carrier form a free commutative monoid, signed completion forms a free abelian group with its Grothendieck extension property, and biadditive composition factors uniquely through generator pairs (GEN-WDP-58, GEN-WDP-59).

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

- `proved_lean_below_e3`: grade E0; 2 Lean reference(s) cited, 0 in this checkout. PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt.
- `proved_lean_external_only`: all 2 cited Lean reference(s) lie outside this checkout. PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout.

## Imported structure

None recorded.

## Bottleneck

Constructs the algebraic signed Z-module and biadditive tensor over integers; does not recover sequential order or select a complex Hilbert space.

## Source status

GEN-WDP-58/59 proved in Lean 4 (AdditiveTensorCompletion.lean)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/AdditiveTensorCompletion.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/AdditiveTensorCompletion.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0576
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0576
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0576_wdp_additive_tensor_completion.md`

- file: [dag/derivations/06_wdp/tfq_0576_wdp_additive_tensor_completion.md](../../../../../../dag/derivations/06_wdp/tfq_0576_wdp_additive_tensor_completion.md)
- sha256 (`lf-normalised`): `68dff655e905cb87d0f4a4f462b45563889f52f3ea5e199782c4dbb71f615efd`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0576
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0576 rust: verified in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WDP-ADDITIVE-TENSOR-COMPLETION` `DERIVED_LEAN`: [PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION](PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION.md) (PROVED_LEAN), [PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION](PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-DAGGER-OBSERVER-GRAM-RADICAL` `DERIVED_LEAN`: [PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL](PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL.md) (PROVED_LEAN)
