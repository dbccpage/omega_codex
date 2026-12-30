module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.PeriodicQuotient

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def LevelPeriodicConstant : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + levelPeriod M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def ThetaLevelOneSpan : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + levelPeriod M Ω m) = thetaLevelFactor M Ω 1 m z * F z) →
    ∃ a : Characteristic g M → ℂ, ∀ z, F z = ∑ c, a c * thetaFunction M Ω z c

def ThetaLevelProductsSpan : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + levelPeriod M Ω m) = thetaLevelFactor M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + levelPeriod M Ω m) = thetaLevelFactor M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + levelPeriod M Ω m) = thetaLevelFactor M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def ThetaMonomialsSpanOf : Prop :=
  LevelPeriodicConstant → ThetaLevelOneSpan → ThetaLevelProductsSpan → ThetaMonomialsSpan

end AbcNumberFields.ThetaHeights
