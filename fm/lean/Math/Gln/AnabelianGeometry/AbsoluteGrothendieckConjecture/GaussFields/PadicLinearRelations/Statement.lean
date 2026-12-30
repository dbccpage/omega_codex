import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Matrix.Mul

namespace AbsoluteGrothendieck.GaussFields.PadicLinearRelations

universe u v w

open scoped BigOperators Matrix

def padicLineProportionality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] (zp : ℤ_[p] →+* F), Function.Injective zp →
  ∀ (J : Type v) [Fintype J] (ω : J → ℤ_[p]) (Ω : J → F), ω ≠ 0 →
    (∀ ψ : J → ℤ_[p], ∑ j, ψ j * ω j = 0 → ∑ j, zp (ψ j) * Ω j = 0) →
    ∃ ζ : F, ∀ j, Ω j = ζ * zp (ω j)

def padicLineVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] (zp : ℤ_[p] →+* F), Function.Injective zp →
  ∀ (J : Type v) [Fintype J] (ω : J → ℤ_[p]) (Ω : J → F), ω ≠ 0 →
    (∀ ψ : J → ℤ_[p], ∑ j, ψ j * ω j = 0 → ∑ j, zp (ψ j) * Ω j = 0) →
  ∀ (G : Type w) (ρ : G → F →+* F) (R : G → Matrix J J ℤ_[p]) (χ : G → ℤ_[p]ˣ),
    (∀ σ x, ρ σ (zp x) = zp x) →
    (∀ σ, (fun j => ρ σ (Ω j)) = (R σ).map zp *ᵥ Ω) →
    (∀ σ, R σ *ᵥ ω = (χ σ : ℤ_[p]) • ω) →
    (∀ c : F, (∀ σ, ρ σ c = zp (χ σ) * c) → c = 0) →
    Ω = 0

end AbsoluteGrothendieck.GaussFields.PadicLinearRelations
