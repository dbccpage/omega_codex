import Mathlib

namespace AbsoluteGrothendieck

def operatorPowerEstimateAndLog : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (δ : ℝ) (n c : ℕ) (E : Type) [AddCommGroup E] (ν : E → ℝ)
      (ψ : AddMonoid.End E),
      0 < δ → 2 ≤ c → 2 ≤ δ * (p : ℝ) ^ (c - 1) →
      (∀ x, 0 ≤ ν x) →
      (∀ x y, ν (x + y) ≤ max (ν x) (ν y)) →
      (∀ x, ν (p • x) ≤ (p : ℝ)⁻¹ * ν x) →
      (∀ x, ν (ψ x) ≤ (p : ℝ) ^ (-(δ / (p : ℝ) ^ n)) * ν x) →
      ∀ x, ν (((1 + ψ) ^ (p ^ (n + c)) - 1) x) ≤ ((p : ℝ) ^ 2)⁻¹ * ν x) ∧
  (∀ (p : ℕ) [Fact p.Prime] (𝕜 : Type) [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
      (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E] [CompleteSpace E]
      (φ : E →L[𝕜] E),
      ‖(p : 𝕜)‖ = (p : ℝ)⁻¹ →
      ‖φ‖ ≤ ((p : ℝ) ^ 2)⁻¹ →
      ∃ L : E →L[𝕜] E,
        HasSum (fun j : ℕ => ((-1 : 𝕜) ^ j / ((j : 𝕜) + 1)) • φ ^ (j + 1)) L ∧
        ‖L‖ ≤ ((p : ℝ) ^ 2)⁻¹)

def existsPowerEstimateConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (δ : ℝ), 0 < δ →
    let c := ⌈2 / δ⌉₊ + 2
    2 ≤ c ∧ 2 ≤ δ * (p : ℝ) ^ (c - 1)

end AbsoluteGrothendieck
