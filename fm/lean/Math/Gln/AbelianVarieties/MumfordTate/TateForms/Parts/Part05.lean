import Mathlib

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
def PartsDef6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (R κ : Type) [Fintype R] [Fintype κ] (Γ : κ → R → ℤ_[l]), LinearIndependent ℤ_[l] Γ →
  ∃ c : ℕ, ∀ ν s I : ℕ, s + I + c ≤ ν → ∃ ε : (R → ZMod (l ^ ν)) → κ → ZMod (l ^ I), ∀ z (a : κ → ℤ_[l]),
    ε (z + fun r => PadicInt.toZModPow ν ((l : ℤ_[l]) ^ s * ∑ k, a k * Γ k r)) = ε z + fun k => PadicInt.toZModPow I (a k)
def BasStmt : Prop := ∀ (l : ℕ) [Fact l.Prime] (R : Type) [Fintype R] (O : Set (R → ℤ_[l])), ∃ (n : ℕ) (Γ : Fin n → R → ℤ_[l]),
  (∀ k, Γ k ∈ O) ∧ LinearIndependent ℤ_[l] Γ ∧ Submodule.span ℤ_[l] (Set.range Γ) = Submodule.span ℤ_[l] O ∧
    ∀ (m : ℕ) (v : Fin m → R → ℤ_[l]), (∀ i, v i ∈ O) → LinearIndependent ℤ_[l] v → m ≤ n
end MumfordTateTateForms.LU
