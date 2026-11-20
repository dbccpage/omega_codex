# [TFQ-0499] python-lean-carrier-bridge

> **Stage**: `GENESIS` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `0306c224-964b-5b0d-ab75-f3f37014c49d`  
> **Parent Derivation**: [TFQ-0486](tfq_0486_genesis_freeze_endpoint_ledger.md)

---

## 1. Abstract & Formal Statement

No refinement proof joins any Python computation to any Lean statement. The sealed Lean is a token-erased abstraction connected to the sealed Python by executable checks only (CL-TOKEN-ERASURE); the Alpha harness's Lean is about harness datatypes, python_driver_refinement is NOT_PROVED and it does not model the new license binding (D4); attempt two's Lean speaks of every history of sealed events and switch markers, and that each edge of a Python run is such a history is read, not proved. Rung two track one's represented state is not bridged to the sealed regime (L-1, which needs an amendment of the seal that is the author's act), and the reading regimes differ: R2L and R2F in Lean, the sealed genesis histories that stop before the requirement in Python.

### Governing Obligation
Keep these two replay results separate from a refinement. A refinement from each cited Python computation to its Lean statement stays open.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> These two replays are sealed Lean histories. They are not a refinement from a Python computation to a Lean statement. Token erasure, the license binding, rung-two track one, and the Python histories that stop before the requirement stay open. Status stays OPEN.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwData_counts`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwEmpty_carriers`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwHistoryF_replays`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwHistoryL_replays`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwHistory_lengths`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwR2L_ne_R2F`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwReplay_ne`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)
- [`lean4/PregenesisPythonLeanCarrierBridge.lean::pgwReqs`](../../../lean4/PregenesisPythonLeanCarrierBridge.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`atlas/finite_obstruction_calculus/genesis/code/rust/src/replay.rs::replay`](../../../atlas/finite_obstruction_calculus/genesis/code/rust/src/replay.rs)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/closeout.txt:37-43`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/closeout.txt:380`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:1077-1080`
  - `dag/derivations/independent/pgw-python-lean-carrier-bridge.md:5`
  - `dag/derivations/evidence/lean_receipts/campaign_pgw-python-lean-carrier-bridge_lean_replay.json:6`
