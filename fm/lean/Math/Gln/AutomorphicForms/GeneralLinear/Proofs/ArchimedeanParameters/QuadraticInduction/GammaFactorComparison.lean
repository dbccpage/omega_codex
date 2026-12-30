import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication

open Filter Complex Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ParameterGodementJacquet GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter

theorem gammaC_ne_zero_of_re_pos₂ {z : ℂ} (h : 0 < z.re) : Gammaℂ z ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos h)
  rw [Ne, cpow_eq_zero_iff]
  intro h'
  have := h'.1
  have hp := Real.pi_pos
  norm_cast at this
  linarith [mul_eq_zero.1 this |>.resolve_left two_ne_zero]

theorem iR_complex_ne_zero_of_re_lt_one (i : ℤ) (z : ℂ) (h : z.re < 1) : iR ℂ (i, z) ≠ 0 := by
  unfold iR iL
  simp only [ddC]
  refine mul_ne_zero (zpow_ne_zero _ I_ne_zero) ?_
  simp only [show ¬ (2 : ℕ) = 1 by norm_num, if_false]
  refine inv_ne_zero (gammaC_ne_zero_of_re_pos₂ ?_)
  have : (0 : ℝ) ≤ (wt ℂ (-i) : ℝ) / 2 := by positivity
  have h2 : (((wt ℂ (-i) : ℕ) : ℂ) / 2).re = (wt ℂ (-i) : ℝ) / 2 := by
    rw [show ((wt ℂ (-i) : ℕ) : ℂ) / 2 = (((wt ℂ (-i) : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [add_re, h2, sub_re, one_re]; linarith

theorem eventually_ER_complex_neg_ne_zero (C : Multiset CharacterEntry) : ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → GaussianGammaProductRight ℂ C (-(t : ℂ)) ≠ 0 := by
  induction C using Multiset.induction_on with
  | empty => exact ⟨0, fun t _ => by simp [GaussianGammaProductRight]⟩
  | cons x C ih =>
    obtain ⟨t₀, h⟩ := ih
    refine ⟨max t₀ x.2.re, fun t ht => ?_⟩
    have e : GaussianGammaProductRight ℂ (x ::ₘ C) (-(t : ℂ)) = exp ((-(t : ℂ) + x.2) ^ 2) * iR ℂ (x.1, -(t : ℂ) + x.2) * GaussianGammaProductRight ℂ C (-(t : ℂ)) := by simp [GaussianGammaProductRight]
    rw [e]
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) (iR_complex_ne_zero_of_re_lt_one _ _ ?_)) (h t (le_trans (le_max_left _ _) ht))
    have := le_trans (le_max_right _ _) ht
    simp only [add_re, neg_re, ofReal_re]; linarith

theorem arch (hdvC : ComplexRealGammaQuotientComparison) (heb : GeneralLinearForms.ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (C R : Multiset CharacterEntry) (H H' : ℂ → ℂ) (dH : Differentiable ℂ H) (dH' : Differentiable ℂ H')
    (nH : ∃ s, H s ≠ 0) (c0 b0 c1 b1 c2 b2 : ℂ) (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0)
    (f0 : ∀ s, H s * GaussianGammaProductRight ℂ C s = c0 * exp (b0 * s) * H' (1 - s) * GaussianGammaProductLeft ℂ C s)
    (f1 : ∀ s, H s * GaussianGammaProductRight ℝ R s = c1 * exp (b1 * s) * H' (1 - s) * GaussianGammaProductLeft ℝ R s)
    (f2 : ∀ s, H s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s = c2 * exp (b2 * s) * H' (1 - s) * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s) :
    R.map Prod.snd = C.map (rA ℂ) + C.map (rB ℂ) := by
  have dG : Differentiable ℂ fun s => H' (1 - s) := dH'.comp ((differentiable_const _).sub differentiable_id)
  have nG : ∃ s, H' (1 - s) ≠ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨t₀, ht⟩ := eventually_ER_complex_neg_ne_zero C
    exact ht t₀ le_rfl (cancel dH (heb ℂ C).2.1 nH (fun s => by rw [f0 s, hn s]; ring) _)
  refine hdvC C R (c0 ^ 2 / (c1 * c2)) (2 * b0 - b1 - b2) (div_ne_zero (pow_ne_zero _ h0) (mul_ne_zero h1 h2)) fun s => ?_
  have dD : Differentiable ℂ fun s => GaussianGammaProductRight ℂ C s ^ 2 * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s) - c0 ^ 2 / (c1 * c2) * exp ((2 * b0 - b1 - b2) * s) *
      (GaussianGammaProductLeft ℂ C s ^ 2 * (GaussianGammaProductRight ℝ R s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s)) :=
    (((heb ℂ C).2.1.pow 2).mul ((heb ℝ R).1.mul (heb ℝ _).1)).sub (((differentiable_const _).mul
      (((differentiable_const _).mul differentiable_id).cexp)).mul (((heb ℂ C).1.pow 2).mul ((heb ℝ R).2.1.mul (heb ℝ _).2.1)))
  have key := cancel dG dD nG (cancel dG (dG.mul dD) nG (cancel dH (dG.mul (dG.mul dD)) nH (cancel dH (dH.mul (dG.mul (dG.mul dD))) nH fun s => ?_))) s
  · exact sub_eq_zero.1 key
  · have e : exp ((2 * b0 - b1 - b2) * s) = exp (b0 * s) ^ 2 / (exp (b1 * s) * exp (b2 * s)) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_sub]; congr 1; push_cast; ring
    have n1 := exp_ne_zero (b1 * s)
    have n2 := exp_ne_zero (b2 * s)
    rw [e]
    have g0 := f0 s; have g1 := f1 s; have g2 := f2 s
    have : H s * (H s * (H' (1 - s) * (H' (1 - s) * (GaussianGammaProductRight ℂ C s ^ 2 * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s) - c0 ^ 2 / (c1 * c2) * (exp (b0 * s) ^ 2 / (exp (b1 * s) * exp (b2 * s))) *
      (GaussianGammaProductLeft ℂ C s ^ 2 * (GaussianGammaProductRight ℝ R s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s)))))) =
      (H s * GaussianGammaProductRight ℂ C s) ^ 2 * (H' (1 - s) ^ 2 * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s)) -
      c0 ^ 2 / (c1 * c2) * (exp (b0 * s) ^ 2 / (exp (b1 * s) * exp (b2 * s))) * H' (1 - s) ^ 2 * GaussianGammaProductLeft ℂ C s ^ 2 * ((H s * GaussianGammaProductRight ℝ R s) * (H s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s)) := by ring
    rw [this, g0, g1, g2]
    field_simp
    ring

end GeneralLinearForms.Proofs₂.QuadraticInductionParameterSum
