# PGW-WDP-FINITE-HERMITIANIZATION

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A supplied rational-linear operator J satisfying J^2 = -I compatible with a symmetric positive-semidefinite bilinear form constructs a Q(i)-Hermitian positive-semidefinite form with the same radical, while leaving the sign of J unselected (GEN-WDP-62, GEN-WDP-63).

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

Requires a supplied compatible complex structure J; positive form alone does not select between J and -J.

## Source status

GEN-WDP-62/63 proved in Lean 4 (FiniteHermitianization.lean)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteHermitianization.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteHermitianization.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0578
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0578
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0578_wdp_finite_hermitianization.md`

- file: [dag/derivations/06_wdp/tfq_0578_wdp_finite_hermitianization.md](../../../../../../dag/derivations/06_wdp/tfq_0578_wdp_finite_hermitianization.md)
- sha256 (`lf-normalised`): `c8b692cba818dc7d78f8967cbc8638cc9e1d9335304fd3c060718c54a4168242`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0578
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0578 rust: verified in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WDP-FINITE-HERMITIANIZATION` `DERIVED_LEAN`: [PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL](PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-BORN-RULE-NONSELECTION` `DERIVED_LEAN`: [PGW-WDP-BORN-RULE-NONSELECTION](PGW-WDP-BORN-RULE-NONSELECTION.md) (PROVED_LEAN)
