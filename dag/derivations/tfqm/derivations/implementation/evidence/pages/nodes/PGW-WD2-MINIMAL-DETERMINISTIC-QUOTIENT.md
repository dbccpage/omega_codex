# PGW-WD2-MINIMAL-DETERMINISTIC-QUOTIENT

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The stabilized relation R_infinity is the coarsest observation-preserving update congruence, and every compatible deterministic quotient factors uniquely through S / R_infinity (WD2-T6).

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

Mechanized in Lean 4 (Wd2.rInfinity_coarsest_congruence and Wd2.minimal_deterministic_quotient_factorization in FiniteDistinction.lean) and checked in Python (minimal_quotient_profile in finite_distinction.py).

## Source status

WD2-T6 mechanized in Lean 4 (FiniteDistinction.lean) and checked in Python (finite_distinction.py)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0565
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/tests/test_finite_distinction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/tests/test_finite_distinction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0565
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0565
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0565_wd2_minimal_deterministic_quotient.md`

- file: [dag/derivations/06_wdp/tfq_0565_wd2_minimal_deterministic_quotient.md](../../../../../../dag/derivations/06_wdp/tfq_0565_wd2_minimal_deterministic_quotient.md)
- sha256 (`lf-normalised`): `62dd9ab3676d87a60e88415cc001504d3b6fcdb6a598e45d9aa403af41732730`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0565
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0565 rust: no Rust certifier required for WD2-T6

## Routes

Incoming (1):

- `PGW-R-WD2-MINIMAL-DETERMINISTIC-QUOTIENT` `DERIVED_LEAN`: [PGW-WD2-FACTORED-REPORT-PRESERVATION](PGW-WD2-FACTORED-REPORT-PRESERVATION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS` `DERIVED_LEAN`: [PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS](PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS.md) (PROVED_LEAN)
