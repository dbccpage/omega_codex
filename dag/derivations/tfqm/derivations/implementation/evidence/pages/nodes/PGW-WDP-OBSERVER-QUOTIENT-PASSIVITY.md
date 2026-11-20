# PGW-WDP-OBSERVER-QUOTIENT-PASSIVITY

Stage: [WDP](../stages/WDP.md). Status: `DEFINITION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Chapter 10 replaces one observer tuple by four declared layers joined by typed adapters: presentation (X, P, q, C), memory (a retention packet), evaluator (D, A, d, J, Γ, T) and policy, with policy not authority; the quotient evaluator computes Φ_O(\[δ\]) = inf_α J(δ − dα), and a terminalizer may return Accept, Reject or Undetermined against observer-profile data. For source adapters, a partial operation descends along onto sort maps iff its output, including undefinedness, is constant on each input fibre after the output map, and a relation descends iff its truth value is fibre-constant. WDP-CH10-D06: a quotient observer is a linear report map R: C¹ → F^k with Rd₀ = 0, entering only as a presentation report and as the induced cost Φ_O(y) = inf{Φ₁(r) : O(r) = y} on im R, with memory, policy and authority refused. WDP-CH10-P01: Φ_O(O q) ≤ Φ₁(q), so no observer reports positive obstruction for an exact class; WDP-CH10-P02 orders a declared observer family by kernel inclusion (identity finest, zero coarsest); WDP-CH10-P03: a report map into a finite grammar G exposes at most |G| visible classes, so more than |G| core classes collide.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Declared presentation, memory, evaluator and policy packets with typed adapters (assumption)

## Bottleneck

Evaluation is not perception or proposal and policy is not authority; Lean observer_passivity_of_infimum takes the fibrewise lower bound as hypothesis and leaves the core-identification clause unformalized, while declared_family_order and grammar_resolution_bound cover P02 and P03 at their finite scope.

## Source status

WDP monograph §10.1-§10.5 WDP-CH10-D01..D06 definitions with P01-P03; Lean Obstruction and ObserverResolution

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/Imported/WitnessedDifference/WitnessedDifference/ObserverResolution.lean`

- file: [lean4/Imported/WitnessedDifference/WitnessedDifference/ObserverResolution.lean](../../../../../../lean4/Imported/WitnessedDifference/WitnessedDifference/ObserverResolution.lean)
- sha256 (`bytes`): `880cf8f70ac1b583e07438f834cc52c2ce9f5e7eeeb2f4829a5393546658e6af`
- cited in: node.lean, record TFQ-0553
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json) (module `Imported.WitnessedDifference.WitnessedDifference.ObserverResolution`): recorded sha256 `880cf8f70ac1b583e07438f834cc52c2ce9f5e7eeeb2f4829a5393546658e6af` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/WitnessedDifference/WitnessedDifference/ObserverResolution.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `declared_family_order` | yes | yes | yes | none | `#print axioms declared_family_order` |
| `grammar_resolution_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms grammar_resolution_bound` |

- counts toward the grade: yes

### Lean: `lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

- file: [lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean](../../../../../../lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean)
- sha256 (`bytes`): `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885`
- cited in: node.lean, record TFQ-0553
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_wdp.json) (module `Imported.WitnessedDifference.WitnessedDifference.Obstruction`): recorded sha256 `b5adb85d12297d203151348422a0400482d6cac0397e8fcc5381c9c8a54c9885` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/WitnessedDifference/WitnessedDifference/Obstruction.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `observer_passivity_of_infimum` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms observer_passivity_of_infimum` |

- counts toward the grade: yes

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_quotient_observer.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/unit_tests/test_quotient_observer.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0553
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quotient_observer.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/quotient_observer.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0553
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0553_wdp_observer_quotient_passivity.md`

- file: [dag/derivations/06_wdp/tfq_0553_wdp_observer_quotient_passivity.md](../../../../../../dag/derivations/06_wdp/tfq_0553_wdp_observer_quotient_passivity.md)
- sha256 (`lf-normalised`): `fa7f9184512f2b095ab251c794b3b286556c13e9cf98393e812a505dc8e6507c`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0553
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:05ceb39d5b1945f0fbc1435f61344d788832e42ffc9969fcfbea4e7e6ab756c0:185-193`
- `external:sha256:05ceb39d5b1945f0fbc1435f61344d788832e42ffc9969fcfbea4e7e6ab756c0:67-128`
- `external:sha256:3a7641ede95a9b216375ab6fae723147f5ceb889a8dc0b5d5219fa6367e8b560::descend`
- `external:upstream/external:sha256:3a7641ede95a9b216375ab6fae723147f5ceb889a8dc0b5d5219fa6367e8b560::descend`

## Routes

Incoming (1):

- `PGW-R-WDP-OBSERVER-QUOTIENT-PASSIVITY` `DERIVED_PROSE`: [PG-WDP-PROTECTED-QUESTIONS](PG-WDP-PROTECTED-QUESTIONS.md) (PROVED_LEAN), [PG-HISTORY-REPORT-CRITERION](PG-HISTORY-REPORT-CRITERION.md) (PROVED_LEAN)

Outgoing (4):

- `OPS-R-AXIS3-RELABELING` `CONDITIONAL_ON_IMPORT`: [OPS-AXIS3-RELABELING](OPS-AXIS3-RELABELING.md) (CONDITIONAL)
- `OPS-R-OBSERVER-TUPLE` `RECORD_PARENT`: [OPS-OBSERVER-TUPLE](OPS-OBSERVER-TUPLE.md) (DEFINITION)
- `PGW-R-WDP-BRIDGE-REPORT-FIBER-OBSERVER` `DERIVED_LEAN`: [PGW-WDP-BRIDGE-REPORT-FIBER-OBSERVER](PGW-WDP-BRIDGE-REPORT-FIBER-OBSERVER.md) (PROVED_LEAN)
- `PGW-R-WDP-GENESIS-BRIDGES-LEDGER` `DERIVED_PROSE`: [PGW-WDP-GENESIS-BRIDGES-LEDGER](PGW-WDP-GENESIS-BRIDGES-LEDGER.md) (DEFINITION)
