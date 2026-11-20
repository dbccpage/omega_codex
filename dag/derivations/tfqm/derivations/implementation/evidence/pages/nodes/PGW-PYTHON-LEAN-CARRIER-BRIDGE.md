# PGW-PYTHON-LEAN-CARRIER-BRIDGE

Stage: [GENESIS](../stages/GENESIS.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> No refinement proof joins any Python computation to any Lean statement. The sealed Lean is a token-erased abstraction connected to the sealed Python by executable checks only (CL-TOKEN-ERASURE); the Alpha harness's Lean is about harness datatypes, python_driver_refinement is NOT_PROVED and it does not model the new license binding (D4); attempt two's Lean speaks of every history of sealed events and switch markers, and that each edge of a Python run is such a history is read, not proved. Rung two track one's represented state is not bridged to the sealed regime (L-1, which needs an amendment of the seal that is the author's act), and the reading regimes differ: R2L and R2F in Lean, the sealed genesis histories that stop before the requirement in Python.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 9
- distinct cited Lean declarations covered by a current replay receipt: 8
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

These two replays are sealed Lean histories. They are not a refinement from a Python computation to a Lean statement. Token erasure, the license binding, rung-two track one, and the Python histories that stop before the requirement stay open. Status stays OPEN.

## Source status

closeout.txt §1 carriers and §9.1 D4; continuation.txt §13 carrier bridges (L-1)

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/PregenesisPythonLeanCarrierBridge.lean`

- file: [lean4/PregenesisPythonLeanCarrierBridge.lean](../../../../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- sha256 (`bytes`): `e992180ffde9fe7bf921f6396ac6dc5f20ecaec1f2adf9577707dfa1267380ce`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json (PregenesisPythonLeanCarrierBridge), receipt dag/derivations/evidence/lean_receipts/pr_320_current_lean_replay.json (PregenesisPythonLeanCarrierBridge), record TFQ-0499
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json) (module `PregenesisPythonLeanCarrierBridge`): recorded sha256 `e992180ffde9fe7bf921f6396ac6dc5f20ecaec1f2adf9577707dfa1267380ce` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/pr_320_current_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/pr_320_current_lean_replay.json) (module `PregenesisPythonLeanCarrierBridge`): recorded sha256 `e992180ffde9fe7bf921f6396ac6dc5f20ecaec1f2adf9577707dfa1267380ce` matches the current file; exit code 0; Lean 4.35.0; Mathlib `-`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build PregenesisPythonLeanCarrierBridge`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pgwData_counts` | yes | yes | yes | none | `#print axioms pgwData_counts` |
| `pgwEmpty_carriers` | yes | yes | yes | none | `#print axioms pgwEmpty_carriers` |
| `pgwHistoryF_replays` | yes | yes | yes | propext | `#print axioms pgwHistoryF_replays` |
| `pgwHistoryL_replays` | yes | yes | yes | propext | `#print axioms pgwHistoryL_replays` |
| `pgwHistory_lengths` | yes | yes | yes | none | `#print axioms pgwHistory_lengths` |
| `pgwR2L_ne_R2F` | yes | yes | yes | none | `#print axioms pgwR2L_ne_R2F` |
| `pgwReplay_ne` | yes | yes | yes | propext | `#print axioms pgwReplay_ne` |
| `pgwReqs` | yes | yes | yes | none | `#print axioms pgwReqs` |

- counts toward the grade: yes

### Rust: `atlas/finite_obstruction_calculus/genesis/code/rust/src/replay.rs`

- file: `atlas/finite_obstruction_calculus/genesis/code/rust/src/replay.rs`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.rust, record TFQ-0499
- counts toward the grade: no

### Python: `atlas/finite_obstruction_calculus/genesis/code/derivation/model.py`

- file: `atlas/finite_obstruction_calculus/genesis/code/derivation/model.py`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: record TFQ-0499
- counts toward the grade: no

### Python: `dag/derivations/02_genesis/checks/pgw-python-lean-carrier-bridge.py`

- file: [dag/derivations/02_genesis/checks/pgw-python-lean-carrier-bridge.py](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/checks/pgw-python-lean-carrier-bridge.py.txt)
- sha256 (`bytes`): `f742c1bc4ca8141cbfb12ee31ffa54972177c54d57c63bede1b4bf87eb297d17`
- cited in: record TFQ-0499

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `main` (python_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/genesis/docs/sources/closeout.txt`

- file: `atlas/finite_obstruction_calculus/genesis/docs/sources/closeout.txt`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt`

- file: `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/02_genesis/tfq_0499_python_lean_carrier_bridge.md`

- file: [dag/derivations/02_genesis/tfq_0499_python_lean_carrier_bridge.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0499_python_lean_carrier_bridge.md)
- sha256 (`lf-normalised`): `18698e1535f7e5cee28cd7c7fdd7b1656be103c2d79f64f05028cdbd0ffccf47`
- generated view: listed, not counted
- cited in: node.source, record TFQ-0499
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json`

- file: [dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json)
- sha256 (`lf-normalised`): `32edb68a509cfe0b31a69cda1f31c10b0d8242249e3881ddce4421d2061f8de6`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/independent/pgw-python-lean-carrier-bridge.md`

- file: [dag/derivations/independent/pgw-python-lean-carrier-bridge.md](../../../../../../dag/derivations/independent/pgw-python-lean-carrier-bridge.md)
- sha256 (`lf-normalised`): `0f8dcc31634fe521f22e51cb1519572293b62282e9b56bbb324f1d777409bfe7`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `PGW-R-PYTHON-LEAN-CARRIER-BRIDGE` `GAP_NO_DERIVATION`: [PGW-GENESIS-FREEZE-ENDPOINT-LEDGER](PGW-GENESIS-FREEZE-ENDPOINT-LEDGER.md) (DEFINITION)

Outgoing (0):

