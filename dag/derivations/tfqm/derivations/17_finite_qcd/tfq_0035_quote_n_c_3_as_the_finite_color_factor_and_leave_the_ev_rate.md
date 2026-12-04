# [TFQ-0035] Quote N_c/3 as the finite color factor and leave the eV rate

> **Stage**: `FINITE_QCD` | **Status**: `COMPUTATIONAL_CONTROL`  
> **UUID**: `1398f398-9c64-54a3-a515-2f265c0fe513`  
> **Parent Derivation**: [TFQ-0034](tfq_0034_keep_the_flavor_gmo_polynomial_away_from_the_color_casimir_control_the.md)

---

## 1. Abstract & Formal Statement

abj_colour_factor returns N_c/3, so the values at three colors and one color are 1 and 1/3, and the squared ratio of those factors is 9. Lean abj_factor_closed and abj_rate_ratio record that rational layer. pion_two_photon_rate_ev then multiplies imported intervals for the pion mass, alpha, and a decay-constant band, using a rational enclosure for pi. The rate interval is not an output of the color-matrix control. A float reading of the eV band cannot authorize the finite Casimir or Fierz statement. The obligation is to quote S(N_c)=N_c/3 as color-factor arithmetic and to leave the rate band outside that claim.

### Governing Obligation
Quote N_c/3 as the finite color factor and leave the eV rate band outside that claim.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`fm/lean/FiniteQFTAndGravity.lean`](../../lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`absent: no local rust twin located for external:sha256:b2756728a2444a8202ad7ab9078b63b94e2b41bb2addc311e7a2b1bebd8d9f44`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0036](tfq_0036_report_the_rust_and_lean_k5_torsion_rank_not_the_opening_paragraph_s.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001.S000`
- **Primary Source Paths**:
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
