# [TFQ-0508] pfp-stealth-cochain-phi1-gamma2

> **Stage**: `AUTHORIZATION` | **Status**: `DEFINITION`  
> **UUID**: `56e8597c-df9b-5aa7-a1dd-dfd73eac6ef2`  
> **Parent Derivation**: [TFQ-0507](tfq_0507_pfp_carrier_origin_nilpotency.md)

---

## 1. Abstract & Formal Statement

When a packet family declares a cochain representation C⁰ → C¹ → C² with maps d₀ and d₁, the discrepancy of a candidate 1-cochain c is measured by the boundary defect Φ₁ = ‖[c]‖ in C¹/im d₀ (the quotient infimum of ‖c − d₀a‖ over 0-cochains a), the cycle defect Γ₂ = ‖d₁c‖ in C², and the total residual Ξ = Φ₁ + Γ₂; a candidate is accepted exactly when Ξ = 0 over the declared observer. Because d₁d₀ = 0, Φ₁ = 0 forces Γ₂ = 0, so Ξ = 0 exactly when Φ₁ = 0. Worked example: on the oriented triangle 0 → 1 → 2 → 0 with one declared face, c = (1, 1, 1) gives Φ₁ = 3 and Γ₂ = 3, so Ξ = 6, while c = (1, 1, −2) = d₀(0, 1, 2) gives Φ₁ = Γ₂ = Ξ = 0.

### Governing Obligation
Compute Φ₁ as the exact quotient infimum and Γ₂ under the declared face map with exact rationals, report both, and accept only at Ξ = 0.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared cochain complex with d₁ ∘ d₀ = 0 and declared norms on C¹ and C² (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> A specification of the PFP education layer with no Lean statement of Φ₁, Γ₂ or Ξ; Φ₁ and Γ₂ measure different things, and their equality in an example does not hold on every complex or norm.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- `missing obligation: no Lean statement of Φ₁, Γ₂ or Ξ`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:c324dc40d52818d23c350f65d7713acab9e81db6593ffcd6dd904086069807bd::PromptCochainEvaluator` (private upstream source, not in this repository)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0509](tfq_0509_pfp_c4_certificate.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `external:sha256:89dcd4882ff47b9393887ff794120b9b9323b996e0fe6a828d9a499627103ea1:79-80`
  - `external:sha256:89dcd4882ff47b9393887ff794120b9b9323b996e0fe6a828d9a499627103ea1:83`
