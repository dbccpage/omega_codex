module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.ThetaMonomials

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def levelThetaSeries (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) (a : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' ℓ : Fin g → ℤ, let u : Fin g → ℂ := fun j => (M : ℂ) * ℓ j + (a j : ℂ) / (k * M)
    exp (Real.pi * I * k * (u ⬝ᵥ Ω *ᵥ u) + 2 * Real.pi * I * k * (u ⬝ᵥ z))

def LevelThetaSeriesAutomorphy : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (k : ℕ), 0 < k → ∀ a : Fin g → ℤ, Differentiable ℂ (levelThetaSeries M Ω k a) ∧
      ∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
        levelThetaSeries M Ω k a (z + levelPeriod M Ω m) =
          thetaLevelFactor M Ω k m z * levelThetaSeries M Ω k a z

def LevelThetaSeriesSpan : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (k : ℕ), 0 < k → ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + levelPeriod M Ω m) = thetaLevelFactor M Ω k m z * F z) →
    ∃ c : (Fin g → Fin (k * M ^ 2)) → ℂ,
      ∀ z, F z = ∑ a, c a * levelThetaSeries M Ω k (fun j => (a j : ℤ)) z

def LevelThetaSeriesProducts : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel Ω →
    ∀ (e : ℕ) (c : Fin g → ℤ),
    ∃ coeff : (Fin g → Fin (M ^ 2)) → (Fin g → Fin ((e + 1) * M ^ 2)) → ℂ, ∀ z,
      levelThetaSeries M Ω (e + 2) c z = ∑ a, ∑ b, coeff a b *
        (levelThetaSeries M Ω 1 (fun j => (a j : ℤ)) z *
          levelThetaSeries M Ω (e + 1) (fun j => (b j : ℤ)) z)

def ThetaLevelProductsSpanOf : Prop :=
  LevelThetaSeriesAutomorphy → LevelThetaSeriesSpan → LevelThetaSeriesProducts →
    ThetaLevelProductsSpan

end AbcNumberFields.ThetaHeights
