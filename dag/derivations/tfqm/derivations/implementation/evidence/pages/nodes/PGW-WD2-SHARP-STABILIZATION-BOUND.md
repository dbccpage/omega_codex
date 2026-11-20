# PGW-WD2-SHARP-STABILIZATION-BOUND

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A finite deterministic Moore machine with state set S and b_0 initial observation classes stabilizes by horizon N \<= |S| - b_0, and the five-state chain reaches the sharp bound N = 3 = 5 - 2 (WD2-T2).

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

- `proved_lean_below_e3`: grade E0; 3 Lean reference(s) cited, 0 in this checkout. PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt.
- `proved_lean_external_only`: all 3 cited Lean reference(s) lie outside this checkout. PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout.

## Imported structure

None recorded.

## Bottleneck

Establishes the strict-refinement partition-cardinality bound N \<= |S| - b_0 and the general m-state sharp chain separation witness at horizon m - 2 in Lean 4; applies to finite deterministic Moore machines.

## Source status

WD2-T2 proved in Lean 4 (FiniteDistinction.lean::Wd2.stabilization_horizon_le_card_sub_b0, Wd2.sharp_chain_general_witness, Wd2.sharp_m5_bound)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0561
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0561
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/wd2_claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/wd2_open_targets.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/02_requiring_derivation/wd2_open_targets.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0561_wd2_sharp_stabilization_bound.md`

- file: [dag/derivations/06_wdp/tfq_0561_wd2_sharp_stabilization_bound.md](../../../../../../dag/derivations/06_wdp/tfq_0561_wd2_sharp_stabilization_bound.md)
- sha256 (`lf-normalised`): `e396218c2846e3f0d09d389c97eff563d2b63df62fb32011d269dbdcad688873`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0561
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0561 rust: verified directly in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WD2-SHARP-STABILIZATION-BOUND` `DERIVED_LEAN`: [PGW-WD2-REFINEMENT-STABILIZATION](PGW-WD2-REFINEMENT-STABILIZATION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WD2-NO-ESCAPE-UPDATE-CONGRUENCE` `DERIVED_LEAN`: [PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE](PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE.md) (PROVED_LEAN)
