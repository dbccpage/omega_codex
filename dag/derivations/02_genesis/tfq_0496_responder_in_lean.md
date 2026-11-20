# [TFQ-0496] responder-in-lean

> **Stage**: `GENESIS` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `bb19a38b-1b3e-5ad3-af65-21e0237ad470`  
> **Parent Derivation**: [TFQ-0486](tfq_0486_genesis_freeze_endpoint_ledger.md)

---

## 1. Abstract & Formal Statement

The sealed responder, a minimum of the sealed candidate space of at most two items and arity at most two under mu1 or mu2, has no Lean counterpart in the second derivation's packages: no Lean statement about a minimum, cost or tie (S-3); the responder's domain excludes ruled regimes, since it refuses to run on a regime holding a uniform rule (S-1); the other demand kind, a same pair that is separable, is not read (S-2); and the distance bound of two is not known to be the grammar's (S-4). Attempt one's G-4 asks for the same responder in Lean, and attempt two's H-1 (the four streamless carriers past the bounds) needs it.

### Governing Obligation
State in Lean the responder's minimum, cost and tie relation over the sealed candidate space, extend its domain to ruled regimes or record why not, and read both demand kinds.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0490](tfq_0490_k_item_delta_grammar.md) k-item-delta-grammar

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Open; the sealed Challenge-3 minimum and tie claims (CL-3-MIN-TWO, CL-3-TIE-CLASSES) concern the Challenge-3 readings and do not supply the second derivation's responder.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- `missing obligation: no Lean statement of the responder's minimum, cost or tie (S-3)`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`atlas/finite_obstruction_calculus/genesis/code/rust/src/minima.rs::min_responses`](../../../atlas/finite_obstruction_calculus/genesis/code/rust/src/minima.rs)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:1081-1084`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:217-223`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/continuation.txt:1054-1059`
