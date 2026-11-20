# PGW-WD2-WORD-KERNEL-AGREEMENT

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> At finite horizon n, the recursive indistinguishability relation R_n of a finite deterministic Moore machine coincides with the intersection of kernels of the observation map composed with update words of length at most n (WD2-L1).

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

Establishes word-kernel agreement R_n = intersect_{|w|\<=n} ker(p o u_w) in Lean 4 for both concrete Nat machines and polymorphic state and alphabet types; does not bound stabilization horizon N (tracked in TFQ-0561).

## Source status

WD2-L1 proved in Lean 4 (FiniteDistinction.lean::Wd2.word_kernel_agreement, Wd2.poly_word_kernel_agreement) and checked in Python

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteDistinction.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0559
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/finite_distinction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0559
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

### Documents and data: `dag/derivations/06_wdp/tfq_0559_wd2_word_kernel_agreement.md`

- file: [dag/derivations/06_wdp/tfq_0559_wd2_word_kernel_agreement.md](../../../../../../dag/derivations/06_wdp/tfq_0559_wd2_word_kernel_agreement.md)
- sha256 (`lf-normalised`): `6f340ca518f860a45d8f020460f6c226b924faf3b7682bdc968b68b7785597ca`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0559
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0559 rust: verified directly in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WD2-WORD-KERNEL-AGREEMENT` `DERIVED_LEAN`: [PGW-WDP-HANDOFF-TO-L1](PGW-WDP-HANDOFF-TO-L1.md) (PROVED_LEAN), [PGW-WDP-FAILED-SAMENESS](PGW-WDP-FAILED-SAMENESS.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WD2-REFINEMENT-STABILIZATION` `DERIVED_LEAN`: [PGW-WD2-REFINEMENT-STABILIZATION](PGW-WD2-REFINEMENT-STABILIZATION.md) (PROVED_LEAN)
