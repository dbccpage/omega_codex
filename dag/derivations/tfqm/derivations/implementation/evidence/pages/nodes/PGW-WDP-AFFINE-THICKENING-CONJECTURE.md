# PGW-WDP-AFFINE-THICKENING-CONJECTURE

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For rational affine support centers thickened by bounded measurement error epsilon \> 0, the three-valued cell classifier with explicit ABSTAIN_NO_RULE abstention classifies separated cells without error, abstains on ambiguous overlap intervals rather than issuing a false decision, and bounds dyadic cell covering cost.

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

- `proved_lean_below_e3`: grade E0; 5 Lean reference(s) cited, 0 in this checkout. PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt.
- `proved_lean_external_only`: all 5 cited Lean reference(s) lie outside this checkout. PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout.

## Imported structure

None recorded.

## Bottleneck

Mechanized in Lean 4 (thickened_affine_cell_soundness, thickened_affine_boundary_abstains, thickened_affine_no_false_verdict, thickened_fiber_not_singleton, and thickened_affine_dyadic_covering_bound in WdpBatch6.lean); applies to bounded rational noise intervals and does not claim unbounded Gaussian tail recovery.

## Source status

Thickened affine cell classifier, sound NO_RULE abstention, and dyadic covering bound mechanized in WdpBatch6.lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0581
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/exact_linear.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/exact_linear.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0581
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/affine_thickening_conjecture.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/affine_thickening_conjecture.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md`

- file: [dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md](../../../../../../dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md)
- sha256 (`lf-normalised`): `ce8cd5f1cded988d82b1fb9f7042a7dd02374a5f92b92898fc2fb0cd487b3346`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0581
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0581 rust: checked in Lean 4 rational arithmetic and Python ExactField

## Routes

Incoming (1):

- `PGW-R-WDP-AFFINE-THICKENING-CONJECTURE` `DERIVED_LEAN`: [PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION](PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION.md) (PROVED_LEAN), [PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION](PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-MERON-M1-CORRELATION-ESTIMATES` `DERIVED_LEAN`: [PGW-WDP-MERON-M1-CORRELATION-ESTIMATES](PGW-WDP-MERON-M1-CORRELATION-ESTIMATES.md) (PROVED_LEAN)
