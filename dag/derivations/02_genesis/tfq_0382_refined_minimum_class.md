# [TFQ-0382] refined-minimum-class

> **Stage**: `GENESIS` | **Status**: `SOURCE_RECORD`  
> **UUID**: `a0733504-b98c-513f-af45-ee85a2d51ae6`  
> **Parent Derivation**: [TFQ-0381](tfq_0381_cost_two_first_separation.md)

---

## 1. Abstract & Formal Statement

Ledger row WDP-P000-008 says Reading L has infinitely many nonisomorphic item-cost minima, while both readings have one refined-cost minimum class at the pair (2, 1). A separate source enumeration at arity at most two is also recorded there: six deltas in three classes for L, and ten in five classes for F. MinimalityF.lean is listed and was not opened. The finite statement still required is to keep the refined class (2, 1) distinct from that unbounded item-cost family, and to keep the arity-at-most-two census as a bounded count rather than a stand-in for the unbounded family.

### Governing Obligation
Both readings have one refined-cost minimum class at (2, 1), while Reading L still has an unbounded family of item-cost minima.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared candidate space of one-step augmentations (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Minimality is relative to the declared finite candidate space; not a global minimality claim.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`absent: no local lean twin located for atlas/finite_obstruction_calculus/genesis/lean4/Derivation/MinimalityF.lean`](../../lean4/)
- [`absent: missing declaration obligation: refined class (2, 1) versus the unbounded reading-L family, file listed and not opened`](../../lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for atlas/finite_obstruction_calculus/genesis/code/rust/src/minima.rs`](../../code/rust/src/)
- [`absent: missing obligation: separate counters for item-cost minima and the refined class`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0383](tfq_0383_closure_round_inequality.md)
- [TFQ-0443](tfq_0443_challenge_source_policies.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F000.S000`, `F000`
- **Primary Source Paths**:
  - `external:sha256:9504a35b2a33de8f85af42c874eb8da62364cbb364219de602dcfa98b26569e1`
