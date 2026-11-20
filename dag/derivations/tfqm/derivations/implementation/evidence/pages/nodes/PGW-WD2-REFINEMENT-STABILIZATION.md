# PGW-WD2-REFINEMENT-STABILIZATION

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Each finite-horizon distinction relation R_n is an equivalence relation, R_{n+1} refines R_n monotonically, and the first step at which R_{n+1} equals R_n persists for all subsequent horizons m \>= n (WD2-T1).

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

Establishes equivalence, monotonic refinement, and permanent stabilization after equality of two consecutive horizon relations; the finite-cardinality pigeonhole bound N \<= |S| - b_0 is tracked separately in TFQ-0561.

## Source status

WD2-T1 proved in Lean 4 (FiniteDistinction.lean)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0560
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0560
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0560_wd2_refinement_stabilization.md`

- file: [dag/derivations/06_wdp/tfq_0560_wd2_refinement_stabilization.md](../../../../../../dag/derivations/06_wdp/tfq_0560_wd2_refinement_stabilization.md)
- sha256 (`lf-normalised`): `2710be5e22417a4dfe78d14fe423bd69e1881afdba61b82b45bcfb2116a6b78e`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0560
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0560 rust: verified directly in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WD2-REFINEMENT-STABILIZATION` `DERIVED_LEAN`: [PGW-WD2-WORD-KERNEL-AGREEMENT](PGW-WD2-WORD-KERNEL-AGREEMENT.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WD2-SHARP-STABILIZATION-BOUND` `DERIVED_LEAN`: [PGW-WD2-SHARP-STABILIZATION-BOUND](PGW-WD2-SHARP-STABILIZATION-BOUND.md) (PROVED_LEAN)
