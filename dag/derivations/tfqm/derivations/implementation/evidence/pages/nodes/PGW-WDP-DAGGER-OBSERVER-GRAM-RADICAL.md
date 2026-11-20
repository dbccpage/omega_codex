# PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> A declared involution on typed generators extends uniquely to signed histories respecting componentwise tensor composition, and the coordinate Gram form of an additive observer is positive semidefinite with radical equal to its observation kernel (GEN-WDP-60, GEN-WDP-61).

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

Establishes in Lean 4 positive semidefiniteness and radical-kernel equality for the integer coordinate Gram form; executable reversal of native guarded edits remains separate.

## Source status

GEN-WDP-60/61 proved in Lean 4 (DaggerObserverPairing.lean)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/DaggerObserverPairing.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/DaggerObserverPairing.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0577
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0577
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0577_wdp_dagger_observer_gram_radical.md`

- file: [dag/derivations/06_wdp/tfq_0577_wdp_dagger_observer_gram_radical.md](../../../../../../dag/derivations/06_wdp/tfq_0577_wdp_dagger_observer_gram_radical.md)
- sha256 (`lf-normalised`): `8ca5b09ff045d9d82d32e57685bd5a4b7b7031a09d3fa80c7e141d0ea9cf512f`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0577
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0577 rust: verified in Lean 4 and Python

## Routes

Incoming (1):

- `PGW-R-WDP-DAGGER-OBSERVER-GRAM-RADICAL` `DERIVED_LEAN`: [PGW-WDP-ADDITIVE-TENSOR-COMPLETION](PGW-WDP-ADDITIVE-TENSOR-COMPLETION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-FINITE-HERMITIANIZATION` `DERIVED_LEAN`: [PGW-WDP-FINITE-HERMITIANIZATION](PGW-WDP-FINITE-HERMITIANIZATION.md) (PROVED_LEAN)
