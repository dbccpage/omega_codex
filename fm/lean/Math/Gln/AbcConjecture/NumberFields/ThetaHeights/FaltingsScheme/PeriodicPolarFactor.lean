module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.PeriodicQuotientAffineFactor

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def EntireQuotientReducedDenominator : Prop :=
  ∀ (g : ℕ) (G H : (Fin g → ℂ) → ℂ), Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    ∃ A B : (Fin g → ℂ) → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ z, G z * B z = H z * A z) ∧
      ∀ A' B' : (Fin g → ℂ) → ℂ, Differentiable ℂ A' → Differentiable ℂ B' →
        (∀ z, G z * B' z = H z * A' z) →
          ∃ C : (Fin g → ℂ) → ℂ, Differentiable ℂ C ∧ ∀ z, B' z = C z * B z

def PeriodicPolarFactorOf : Prop :=
  EntireQuotientReducedDenominator → PeriodicPolarFactor

end AbcNumberFields.ThetaHeights
