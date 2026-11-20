# [TFQ-0146] Kraus channels and completely positive maps

> **Stage**: `IMPLEMENTATION_CORE` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `9e7e608d-6b41-53c3-ad74-587933e8ae7a`  
> **Parent Derivation**: [TFQ-0144](tfq_0144_projective_measurement_and_instruments.md)

---

## 1. Abstract & Formal Statement

Covers quantum_channel.rs, kraus_operators.rs, completely_positive_map.rs, and exact_channel.rs. quantum_channel.rs is the finite Kraus and CPTP face; floating-point parameters do not admit a channel, and exact admission is ExactKrausChannel. The other files are the Kraus-set face, the Choi isomorphism, and one declared Q(i) channel in weighted Kraus, Choi, and Stinespring forms. A Python replay and a Lean 4 declaration would still have to match that split between the diagnostic face and exact admission.

### Governing Obligation
Match the split between the diagnostic f64 channel face and exact Q(i) admission of one weighted Kraus channel.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`absent: no local lean twin located for lean4/quantum_mechanics`](../../lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for external:sha256:e17359f64c885efb596f3390cf43cc40c25011d24ded59d783982b1eb15318df`](../../code/rust/src/)
- [`absent: no local rust twin located for external:sha256:f9524f04849fbcf050732a37538c094a15f1dd5b7f595c305b887ec0ec53924d`](../../code/rust/src/)
- [`absent: no local rust twin located for external:sha256:20c361c780a68479d8e8c05571ebcf3819f28a5caceb2a2850bb9c45a9bd8cde`](../../code/rust/src/)
- [`absent: no local rust twin located for external:sha256:19f735a77b55e8182884060c73a1c66ccc64e14b24e1c3d5a173d64f8fe5b024`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0147](tfq_0147_weighted_stinespring_realizations.md)
- [TFQ-0153](tfq_0153_no_signalling_and_classical_storage.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001.S000`
- **Primary Source Paths**:
  - `external:git-tree:662d50fe40fdbf9e98bc3ae140d0355d3b3a45f5`
