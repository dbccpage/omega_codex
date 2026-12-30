module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.PeriodicQuotient

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

def PeriodicPolarFactor : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + levelPeriod M Ω m) * H z = G z * H (z + levelPeriod M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + levelPeriod M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def ExponentialFactorAffine : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + levelPeriod M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + levelPeriod M Ω m)) * B (z + levelPeriod M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def PeriodicQuotientAffineFactorOf : Prop :=
  PeriodicPolarFactor → ExponentialFactorAffine → PeriodicQuotientAffineFactor

end AbcNumberFields.ThetaHeights
