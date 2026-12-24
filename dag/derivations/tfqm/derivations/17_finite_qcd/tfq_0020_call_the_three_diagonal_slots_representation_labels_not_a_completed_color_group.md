# [TFQ-0020] Call the three diagonal slots representation labels, not a completed color group

> **Stage**: `FINITE_QCD` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `866d89c4-decb-5c59-9352-52cf31158727`  
> **Parent Derivation**: [TFQ-0019](tfq_0019_keep_the_weighted_m_3_q_i_family_distinct_from_a_finite_subgroup_of_su_3.md)

---

## 1. Abstract & Formal Statement

On those weighted generators the same Rust report records the fundamental Casimir sum as (4/3) times the 3 by 3 identity and the adjoint action sum as 3 times each basis element. Lean FiniteQM.lean names the same rationals in su3_casimir_and_channel_identities: C_F(3)=4/3 and C_A(3)=3. The three diagonal slots of T_3 and T-tilde_8 are representation labels for a declared three-dimensional carrier. su_n.rs still treats the carrier dimension as an input. The obligation is to call these labels a finite representation shadow for three colors, not a completed color group.

### Governing Obligation
Call the three diagonal slots representation labels, not a completed color group.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`fm/lean/Sciences/Physics/Quantum/FiniteQM.lean`](../../lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for external:sha256:b76d75cf31011b45adf41918beb988b8a475fb6967032f0649c5a0fb300eba30`](../../code/rust/src/)
- [`code/rust/src/engine/engine_lie_theory/src/su_n.rs`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0021](tfq_0021_record_channel_factors_as_casimir_arithmetic_not_as_composites.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001.S000`
- **Primary Source Paths**:
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
