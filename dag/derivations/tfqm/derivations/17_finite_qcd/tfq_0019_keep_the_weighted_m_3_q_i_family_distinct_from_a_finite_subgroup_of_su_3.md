# [TFQ-0019] Keep the weighted M_3(Q(i)) family distinct from a finite subgroup of SU(3)

> **Stage**: `FINITE_QCD` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `45bea6fc-1760-5308-bac3-5e3c3c7a3667`  
> **Parent Derivation**: [TFQ-0018](tfq_0018_treat_c_n_as_a_declared_label_space_before_any_graph_attachment.md)

---

## 1. Abstract & Formal Statement

qcd_beta0_wilson_confinement_control.rs, QM-221, builds eight weighted generators in M_3(Q(i)). The first seven are half the usual off-diagonal and Cartan patterns with weight 1, and T-tilde_8 is (1/2) diag(1,1,-2) with weight 1/3, avoiding a bare sqrt(3) in the matrix entries. The Rust report asks each generator to be Hermitian and traceless, the weighted trace pairing to equal (1/2) delta_ab on all 64 pairs, and the Jacobi sum to vanish on all 512 ordered triples. Python su3_weighted_generators repeats that arithmetic with fractions. This is a finite matrix control. It does not define a lattice link in SU(3).

### Governing Obligation
Keep the weighted M_3(Q(i)) family distinct from a finite subgroup of SU(3).

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`fm/lean/FiniteQM.lean`](../../lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for external:sha256:b76d75cf31011b45adf41918beb988b8a475fb6967032f0649c5a0fb300eba30`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0020](tfq_0020_call_the_three_diagonal_slots_representation_labels_not_a_completed_color_group.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001.S000`
- **Primary Source Paths**:
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
