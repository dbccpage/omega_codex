# PGW-WDP-BORN-RULE-NONSELECTION

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Positivity, normalization, phase invariance, and affinity admit a one-parameter family of state-effect readouts distinct from trace pairing, showing in this finite model that trace Born weights require an additional assumption (GEN-WDP-65).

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

Mechanized in Lean 4 (born_numerator_identity and probability_normalized in FiniteStateEffectReadout.lean plus deformed_probability_normalized, deformed_probability_nonnegative, and born_rule_nonselection_gen_wdp_65 in WdpBatch3.lean) and checked in Python quantum.py.

## Source status

GEN-WDP-65 mechanized in Lean 4 (FiniteStateEffectReadout.lean, WdpBatch3.lean) and checked in Python

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteStateEffectReadout.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/FiniteStateEffectReadout.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0579
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch3.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0579
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quantum.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0579
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0579_wdp_born_rule_nonselection.md`

- file: [dag/derivations/06_wdp/tfq_0579_wdp_born_rule_nonselection.md](../../../../../../dag/derivations/06_wdp/tfq_0579_wdp_born_rule_nonselection.md)
- sha256 (`lf-normalised`): `5d6df95ae3aee2c787b9793aa48cb2303f33ea8d4a53b92efb60d8ed52c0d62c`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0579
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0579 rust: checked in Lean 4 and Python state-effect readout fixtures

## Routes

Incoming (1):

- `PGW-R-WDP-BORN-RULE-NONSELECTION` `DERIVED_LEAN`: [PGW-WDP-FINITE-HERMITIANIZATION](PGW-WDP-FINITE-HERMITIANIZATION.md) (PROVED_LEAN)

Outgoing (1):

- `PGW-R-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION` `DERIVED_LEAN`: [PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION](PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION.md) (PROVED_LEAN)
