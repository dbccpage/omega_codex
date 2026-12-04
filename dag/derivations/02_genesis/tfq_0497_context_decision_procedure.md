# [TFQ-0497] context-decision-procedure

> **Stage**: `GENESIS` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `5e9af5a2-14e5-5838-8153-60f15fb2000d`  
> **Parent Derivation**: [TFQ-0486](tfq_0486_genesis_freeze_endpoint_ledger.md)

---

## 1. Abstract & Formal Statement

A finite Genesis context decision procedure in the existing Regime enumerates every admitted form with all arity-matched slot tuples containing a hole, including multiple holes and uniform all-tuples rule coverage. Collapse and separability are decidable; returned witnesses distinguish, and no witness is equivalent to collapse. Computed profiles coincide exactly for collapsed data, their finite image cardinality equals the cardinality of the observational quotient, holding two is equivalent to at least two classes, and form exhaustion is decidable. First-count existence, Y-2 history-level uniformity necessity and external implementation refinement remain open.

### Governing Obligation
Use the complete finite context decisions for the remaining first-count and Y-2 history claims under their explicit predicates; establish the external implementation refinement separately.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The finite context, class-count, holding-two and exhaustion clauses have local Lean evidence for arbitrary finite regimes in the declared slot/all-tuples-rule language. The bundled node remains OPEN for first-count existence, Y-2 necessity and the external Python/Rust refinement; the earlier unary-only mirror is not used as a full context decider.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.classCount_eq_quotient_card`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.collapseTest_correct`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.exhaustionTest_correct`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.holdsTwo_iff_classCount`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.mem_contexts`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.profile_eq_iff`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.uniform_rule_exhausted`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.witness_none_iff`](../../../lean4/GenesisContextDecision.lean)
- [`fm/lean/Studies/GenesisContextDecision.lean::GenesisContextDecision.witness_sound`](../../../lean4/GenesisContextDecision.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`atlas/archive/000_genesis/003_u1_genesis/code/rust/src/context.rs::contexts`](../../../atlas/archive/000_genesis/003_u1_genesis/code/rust/src/context.rs)

---

## 4. Downstream Derivations (Outgoing DAG Links)

*None (Leaf or Terminal derivation in current tree)*

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/archive/000_genesis/003_u1_genesis/docs/sources/continuation.txt:1073-1076`
  - `atlas/archive/000_genesis/003_u1_genesis/docs/sources/continuation.txt:484`
  - `atlas/archive/000_genesis/003_u1_genesis/docs/sources/continuation.txt:171-175`
  - `dag/derivations/independent/pgw-context-decision-procedure.md:5-8`
