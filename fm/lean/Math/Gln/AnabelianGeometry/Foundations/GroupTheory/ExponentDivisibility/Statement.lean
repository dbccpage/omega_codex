import Mathlib

namespace PadicSections.G

def FreeT5 : Prop :=
  ∀ (Nm Γ : Type) [Group Nm] [Group Γ] [Fintype Γ] (d₀ d₁ e : ℕ),
    1 ≤ d₀ → 1 ≤ d₁ → 1 ≤ e →
    (∀ r : ℕ, r.Prime → r ∣ Fintype.card Γ →
      d₀.factorization r < e ∧ (Fintype.card Γ * d₁).factorization r < e) →
    ∀ (deg be : Nm →* Multiplicative
        (ZMod (∏ r ∈ (Fintype.card Γ).primeFactors, r ^ e)))
      (om : Nm →* Γ) (B : Subgroup Nm) (t₀ b : Nm),
      Multiplicative.toAdd (deg t₀) = (d₀ : ZMod _) → b ∈ B →
      Multiplicative.toAdd (deg b) = (d₁ : ZMod _) →
      (∀ t : Nm, ∃ i : ℕ, (i : ZMod _) * Multiplicative.toAdd (be t) = Multiplicative.toAdd (deg t)
        ∧ (t ∈ B → om t ^ i = 1)) →
      ∀ t ∈ B, om t ^ d₀ = 1

end PadicSections.G
