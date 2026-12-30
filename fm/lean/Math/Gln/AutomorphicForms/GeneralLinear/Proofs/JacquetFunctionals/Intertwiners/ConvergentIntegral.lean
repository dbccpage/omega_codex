import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwiners.PolarIntegration

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : St_k1 → St_k2 → St_psi → ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → SimpleRootIntertwiningIntegral := by
  intro _ _ _ sc _ 𝕜 _ _ _ μ n c p q ρ hSD hq hρ L hσ f hf
  have := hSD.1
  have hpq : p ≠ q := by intro e; rw [e] at hq; omega
  set χ := L.getD p 0 - L.getD q 0 with hχ
  have hH : IsSmoothAnnulusCutoff (fun v : 𝕜 × 𝕜 => (ρ √(ss v) : ℂ) * hv p q f v) := annulusCutoff_mul_of_smooth hpq (annulusCutoff_radial ρ hρ.1 hρ.2.1) hf.1
  have P := polar μ (sc 𝕜 μ hSD.1) χ hσ _ hH (fun y => f (iv p q 1 y)) ρ hρ.2.2 (fun t y => by
    show (ρ √(ss (t.val, t.val * y)) : ℂ) * f (iv p q t.val (t.val * y)) = _
    rw [ss_mul_eq_norm_sq_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hom hf hq t y]
    ring)
  have e1 : ∀ y, f (transpositionMatrix₂ p q * ex (single p q y)) = ch (L.getD p 0) (-1 : 𝕜ˣ) * f (iv p q 1 y) := apply_swap_mul_exp_single hf hq
  simp only [e1]
  refine ⟨P.1.const_mul _, ?_⟩
  unfold Ell NormalizedTateIntegral
  rw [if_pos hσ, zetaIntegral_eq_integral_additiveKernel, integral_const_mul, ← P.2]
  have e2 : ∀ t, rankOneRadialIntegral μ p q ρ f t = ∫ y, (ρ √(ss (t, y)) : ℂ) * hv p q f (t, y) ∂μ := fun t => by
    unfold rankOneRadialIntegral; congr 1; funext y; rw [mul_comm]; rfl
  simp only [e2]
  have e3 := archimedeanChar_neg_one_mul_self (𝕜 := 𝕜) (L.getD p 0)
  linear_combination (-(iL 𝕜 χ * ∫ t, (∫ y, (ρ √(ss (t, y)) : ℂ) * hv p q f (t, y) ∂μ) * Kf χ t ∂μ)) * e3

end GeneralLinearForms.Proofs₂.IntertwinerConvergentIntegral
