# PGW-WDP-BRIDGE-REPORT-FIBER-OBSERVER

Stage: [WDP](../stages/WDP.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> GEN-WDP-03: with actual cases X, a declared evaluation report E: X → Reports and a protected admission or permission decision A: X → Decisions, a decoder on the actual image of E exists exactly when E(x) = E(y) implies A(x) = A(y); necessity applies the decoder to equal reports, sufficiency assigns each occupied report the decision of any representative, and equal reports with unequal decisions forbid every decoder and every report-only postprocessor. GEN-WDP-06 records that event multisets can lose final state, final states can lose occurrence counts, and fresh hashes can bind false receipts. This is the fibre criterion of the S(n)/MSS-N hand-off (TFQ-0338) and of WDP adapter descent (TFQ-0553), so a protected question passes from the realized report to a WDP observer exactly when it is constant on the fibres of the declared report.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 5
- cited Lean, Rust or Python symbols found in their in-repo files: 8
- distinct cited Lean declarations covered by a current replay receipt: 8
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Declared report map from the S(n)/MSS-N realized report image to the WDP observer presentation, with the protected decision on the actual cases (assumption)

## Bottleneck

The maps are declared. The result constructs no evaluator, permission grantor or physical authenticity test. The decoder is classical/noncomputable in general. Unused reports require no default value, and the empty case is included. Original target retained as an obligation: GEN-WDP-03: with actual cases X, a declared evaluation report E: X → Reports and a protected admission or permission decision A: X → Decisions, a decoder on the actual image of E exists exactly when E(x) = E(y) implies A(x) = A(y); necessity applies the decoder to equal reports, sufficiency assigns each occupied report the decision of any representative, and equal reports with unequal decisions forbid every decoder and every report-only postprocessor. GEN-WDP-06 records that event multisets can lose final state, final states can lose occurrence counts, and fresh hashes can bind false receipts. This is the fibre criterion of the S(n)/MSS-N hand-off (TFQ-0338) and of WDP adapter descent (TFQ-0553), so a protected question passes from the realized report to a WDP observer exactly when it is constant on the fibres of the declared report. Prior boundary: Conditional on the declared report and protected question; the criterion derives no evaluator, grantor or permission, and a successful evaluation alone does not determine authorization (GEN-WDP-04).

## Source status

GEN-WDP-03 and GEN-WDP-06 mechanized in ReportFiberDescent.lean, ProposalAdmissionBridge.lean, and WdpBatch4.lean

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch4.lean`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch4.lean`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.lean, record TFQ-0556
- counts toward the grade: no

### Lean: `lean4/Imported/WitnessedDifference/WitnessedDifference/ProposalAdmissionBridge.lean`

- file: [lean4/Imported/WitnessedDifference/WitnessedDifference/ProposalAdmissionBridge.lean](../../../../../../lean4/Imported/WitnessedDifference/WitnessedDifference/ProposalAdmissionBridge.lean)
- sha256 (`bytes`): `96cc6757237ae9cfcc72783b985ad3f8b77e0452928dc43cf0a2f653475248a2`
- cited in: node.lean, record TFQ-0556
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_pregenesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_pregenesis.json) (module `Imported.WitnessedDifference.WitnessedDifference.ProposalAdmissionBridge`): recorded sha256 `96cc6757237ae9cfcc72783b985ad3f8b77e0452928dc43cf0a2f653475248a2` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/WitnessedDifference/WitnessedDifference/ProposalAdmissionBridge.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `factorization_iff_fiber_constancy` | yes | yes | yes | Classical.choice | `#print axioms factorization_iff_fiber_constancy` |

- counts toward the grade: yes

### Lean: `fm/lean/Math/InformationTheory/ReportFiberDescent.lean`

- file: [fm/lean/Math/InformationTheory/ReportFiberDescent.lean](../../../../../../lean4/ReportFiberDescent.lean)
- sha256 (`bytes`): `10d9dba7602b9931ced83b8d050aaa4d547e08502ca3d8915d04a7215bad1237`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json (ReportFiberDescent), receipt dag/derivations/evidence/lean_receipts/pr_380_round2_replay.json (ReportFiberDescent), record TFQ-0556
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json) (module `ReportFiberDescent`): recorded sha256 `10d9dba7602b9931ced83b8d050aaa4d547e08502ca3d8915d04a7215bad1237` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_380_round2_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_380_round2_replay.json) (module `ReportFiberDescent`): recorded sha256 `10d9dba7602b9931ced83b8d050aaa4d547e08502ca3d8915d04a7215bad1237` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound; only standard axioms: yes
- check: `cd lean4 && lake build ReportFiberDescent`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ReportFiberDescent.ConstantOnFibers` | yes | yes | yes | none | `#print axioms ReportFiberDescent.ConstantOnFibers` |
| `ReportFiberDescent.Image` | yes | yes | yes | none | `#print axioms ReportFiberDescent.Image` |
| `ReportFiberDescent.joint_report_sufficient` | yes | yes | yes | none | `#print axioms ReportFiberDescent.joint_report_sufficient` |
| `ReportFiberDescent.lifted` | yes | yes | yes | none | `#print axioms ReportFiberDescent.lifted` |
| `ReportFiberDescent.lost_bit_obstruction` | yes | yes | yes | none | `#print axioms ReportFiberDescent.lost_bit_obstruction` |
| `ReportFiberDescent.postprocess_obstruction` | yes | yes | yes | none | `#print axioms ReportFiberDescent.postprocess_obstruction` |
| `ReportFiberDescent.unique_decoder_iff` | yes | yes | yes | Classical.choice, Quot.sound | `#print axioms ReportFiberDescent.unique_decoder_iff` |

- counts toward the grade: yes

### Python: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/proposal_admission_bridge.py`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/code/witnessed_difference/proposal_admission_bridge.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0556
- counts toward the grade: no

### Python: `dag/derivations/06_wdp/checks/pgw-wdp-bridge-report-fiber-observer.py`

- file: [dag/derivations/06_wdp/checks/pgw-wdp-bridge-report-fiber-observer.py](../../../../../../dag/derivations/06_wdp/checks/pgw-wdp-bridge-report-fiber-observer.py)
- sha256 (`bytes`): `c7990400af7bea437cd1760f181c2f681834b89d909e82b04f552fa14d505a50`
- cited in: record TFQ-0556
- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_to_wdp_derivation_programme.md`

- file: `atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_to_wdp_derivation_programme.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/06_wdp/tfq_0556_wdp_bridge_report_fiber_observer.md`

- file: [dag/derivations/06_wdp/tfq_0556_wdp_bridge_report_fiber_observer.md](../../../../../../dag/derivations/06_wdp/tfq_0556_wdp_bridge_report_fiber_observer.md)
- sha256 (`lf-normalised`): `133625e98f5bd0de01853915ba132e3ff56f0a4a53b2bbe300ee435bf7b4864b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0556
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-wdp-bridge-report-fiber-observer_lean_replay.json)
- sha256 (`lf-normalised`): `cdaa2ff30bb7905eb0a52ac9ee2247230840ef8c83f8f87258f945b7834e0492`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/pgw-wdp-bridge-report-fiber-observer.md`

- file: [dag/derivations/independent/pgw-wdp-bridge-report-fiber-observer.md](../../../../../../dag/derivations/independent/pgw-wdp-bridge-report-fiber-observer.md)
- sha256 (`lf-normalised`): `fbb509b3be63cfe7d2b150e228deee54d05c690ff312f2f00352f849cba89255`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:8f12bd5921d1b1e472ecaf9c5d7ccbc467a2b808ccd452c695dcfbac42e7bc55::ProposalAdmissionModel`
- `external:sha256:a11697dcdf5788b476d5c2e541b635a81c03e665684f69bd260bc463a03ee458:81-92`
- `external:upstream/external:sha256:8f12bd5921d1b1e472ecaf9c5d7ccbc467a2b808ccd452c695dcfbac42e7bc55::ProposalAdmissionModel`

## Routes

Incoming (1):

- `PGW-R-WDP-BRIDGE-REPORT-FIBER-OBSERVER` `DERIVED_LEAN`: [PGW-WDP-GENESIS-BRIDGES-LEDGER](PGW-WDP-GENESIS-BRIDGES-LEDGER.md) (DEFINITION), [PGW-WDP-OBSERVER-QUOTIENT-PASSIVITY](PGW-WDP-OBSERVER-QUOTIENT-PASSIVITY.md) (DEFINITION)

Outgoing (4):

- `APP-R-AUTHF-LOGICAL-EXTERNALITY` `DERIVED_LEAN`: [AUTHF-LOGICAL-EXTERNALITY](AUTHF-LOGICAL-EXTERNALITY.md) (PROVED_LEAN)
- `APP-R-AUTHF-SELF-RECEIPT-TOY` `DERIVED_LEAN`: [AUTHF-SELF-RECEIPT-TOY](AUTHF-SELF-RECEIPT-TOY.md) (PROVED_LEAN)
- `PGW-R-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL` `DERIVED_LEAN`: [PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL](PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL.md) (PROVED_LEAN)
- `PGW-R-WDP-SYNTHESIS-TRUNK-TIERS` `DERIVED_PROSE`: [PGW-WDP-SYNTHESIS-TRUNK-TIERS](PGW-WDP-SYNTHESIS-TRUNK-TIERS.md) (DEFINITION)
