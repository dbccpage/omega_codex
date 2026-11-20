# PGW-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Enlarged Genesis bridge obligation GEN-WDP-O03: on the 3-dimensional commuting swap cube {0,1}^3, the 3-cell boundary of the six square 2-face holonomies vanishes identically (d_2 d_1 = 0), so five coherent square faces force all six permutation schedules to have equal holonomy, whereas puncturing a 2-face obstructs path coherence.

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

- `proved_lean_below_e3`: grade E0; 4 Lean reference(s) cited, 0 in this checkout. PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt.
- `proved_lean_external_only`: all 4 cited Lean reference(s) lie outside this checkout. PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout.

## Imported structure

None recorded.

## Bottleneck

Mechanized in Lean 4 (guarded_3cube_boundary_d2_d1_zero, guarded_3cube_all_six_paths_equal, and punctured_2face_holonomy_obstruction in WdpBatch6.lean alongside replay_iff_prefixSafe in GuardedScheduleTopology.lean); arbitrary infinite-dimensional CW complexes remain outside the finite cube model.

## Source status

GEN-WDP-O03 finite 3-cube filler coherence and punctured-face obstruction mechanized in GuardedScheduleTopology.lean and WdpBatch6.lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/GuardedScheduleTopology.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/GuardedScheduleTopology.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0568
- counts toward the grade: no

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch6.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0568
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/obstruction.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/obstruction.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0568
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0568_wdp_bridge_o03_guarded_history_coherence.md`

- file: [dag/derivations/06_wdp/tfq_0568_wdp_bridge_o03_guarded_history_coherence.md](../../../../../../dag/derivations/06_wdp/tfq_0568_wdp_bridge_o03_guarded_history_coherence.md)
- sha256 (`lf-normalised`): `53e5c288f20e7f067bcc27338355b41288e2db45a7cc2abd2a02c816c95dc24a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0568
- counts toward the grade: no

## Absences recorded by the TFQ records

- TFQ-0568 rust: checked in Lean 4 and Python obstruction signature witnesses

## Routes

Incoming (1):

- `PGW-R-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE` `DERIVED_LEAN`: [PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR](PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR.md) (PROVED_LEAN), [PG-WDP-GENESIS-BRIDGE-OBLIGATIONS](PG-WDP-GENESIS-BRIDGE-OBLIGATIONS.md) (PROVED_LEAN)

Outgoing (2):

- `PGW-R-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION` `DERIVED_LEAN`: [PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION](PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION.md) (PROVED_LEAN)
- `PGW-R-WDP-OUT-2-GUARDED-SWAP-COHERENCE` `DERIVED_LEAN`: [PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE](PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE.md) (PROVED_LEAN)
