import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.Main
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isAugmentationAddCocycle_of_isL_of_mulCocycle {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {c ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (hc : IsOneUnitMulCocycle p H a c) (hν : ∀ σ ∈ H, IsIntegralLogarithm p (c σ) (ν σ)) :
    IsAugmentationAddCocycle p H a ν := by
  obtain ⟨hcont, hc1, hcoc⟩ := hc
  refine ⟨integralCoeffContinuousOn_integralLogarithm (S := (H : Set (padicInertiaSubgroup p))) hc1 hν hcont, fun σ hσ => ?_, fun σ hσ τ hτ => ?_⟩
  · obtain ⟨ν', h1, h2⟩ := exists_isIntegralLogarithm (c σ) (hc1 σ hσ)
    rw [isIntegralLogarithm_unique (hν σ hσ) h1]
    exact ((two_le_order_iff_constantCoeff_lin ν').1 h2).1
  · have e1 := hν (σ * τ) (H.mul_mem hσ hτ)
    rw [hcoc σ hσ τ hτ] at e1
    have e2 := isIntegralLogarithm_mul (hc1 σ hσ) (by rw [push_cc]; exact hc1 τ hτ) (hν σ hσ)
      (isIntegralLogarithm_push (a σ) (hc1 τ hτ) (hν τ hτ))
    exact isIntegralLogarithm_unique e1 e2

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
