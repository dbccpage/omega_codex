# [TFQ-0454] sealed-terminal-statement

> **Stage**: `GENESIS` | **Status**: `PROVED_LEAN`  
> **UUID**: `1339dd05-26d5-5bf4-92d6-00047e85a2b6`  
> **Parent Derivation**: [TFQ-0451](tfq_0451_no_endogenous_demand_generator.md)

---

## 1. Abstract & Formal Statement

Section 11 of the sealed manuscript states the terminal result within the declared metatheory and candidate grammar, with one tag per clause. Clauses (a) to (c) are theorems: the initial inscription generates nothing and supply without admission never changes state; admission without judgment structure yields total collapse, so admission need not increase expressive power; and the first separation costs exactly two items in both readings. Clause (d) is a theorem for reading L (three tied mu1 classes and an infinite arity family), a bounded theorem for the five reading-F classes, and a theorem for mu2 uniqueness up to isomorphism in both readings, and clause (e) is the response-existence theorem. Clause (f) is a bounded theorem: no endogenous demand generator was derived and closure terminates within n(n−1)/2 rounds, 1 and 3 rounds in the baselines. Clause (g) is a finite computation, the external policy reaching depth 15 with mu2 quotient trees of 963 and 1847 nodes, and clause (h) is unresolved: both admission readings survive.

### Governing Obligation
Carry each terminal clause (a) to (h) with its own tag and scope, and promote none of them beyond that tag.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Further Prerequisites
- [TFQ-0452](tfq_0452_identity_is_index_not_profile.md) identity-is-index-not-profile
- [TFQ-0453](tfq_0453_minimal_or_initial_refused.md) minimal-or-initial-refused

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The clauses keep separate tags: (f) is bounded, (g) is a finite computation whose continuation past the exported depths is unresolved, (h) is unresolved, and no unboundedness or reading selection is claimed.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean::WitnessedDifference.WdpBatch7.sealed_terminal_clauses_a_to_f_bundle`](../../../atlas/finite_obstruction_calculus/witnessed_difference_programme/lean4/WitnessedDifference/WdpBatch7.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of the composed statement; its clauses carry their own checks`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0455](tfq_0455_d2_initial_pointed.md)
- [TFQ-0461](tfq_0461_genesis_three_axis_verdict.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt:650-658`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt:679-686`
  - `atlas/finite_obstruction_calculus/genesis/docs/sources/genesis_source.txt:697-699`
