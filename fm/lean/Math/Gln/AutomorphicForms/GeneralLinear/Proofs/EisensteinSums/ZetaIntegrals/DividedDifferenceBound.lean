import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorNonvanishingFar
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.EisensteinSums

theorem dd1 : dd ℝ = 1 := Module.finrank_self ℝ

theorem leftGammaFactor_ne_zero (i : ℤ) (w : ℂ) (h : 0 < w.re) : iL ℝ (i, w) ≠ 0 := by
  unfold iL
  rw [if_pos dd1]
  apply inv_ne_zero
  apply Complex.Gammaℝ_ne_zero_of_re_pos
  have h0 : (0 : ℝ) ≤ (wt ℝ i : ℝ) := Nat.cast_nonneg _
  simp only [Complex.add_re, Complex.natCast_re]
  linarith

theorem rightGammaFactor_ne_zero (i : ℤ) (w : ℂ) (h : w.re < 1) : iR ℝ (i, w) ≠ 0 := by
  unfold iR
  apply mul_ne_zero
  · exact zpow_ne_zero _ Complex.I_ne_zero
  · apply leftGammaFactor_ne_zero
    simp only [Complex.sub_re, Complex.one_re]
    linarith

theorem bd (L : Multiset CharacterEntry) : ∃ σ : ℝ, ∀ x ∈ L, |x.2.re| ≤ σ := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨σ, h⟩ := ih
    refine ⟨max σ |a.2.re|, fun x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact le_max_right _ _
    · exact (h x hx).trans (le_max_left _ _)

theorem main : RealGammaFactorsNoZerosFar := by
  intro L
  obtain ⟨σ, h⟩ := bd L
  refine ⟨σ, fun s hs => ?_, fun s hs => ?_⟩
  · unfold GaussianGammaProductLeft
    apply Multiset.prod_ne_zero
    intro h0
    obtain ⟨x, hx, he⟩ := Multiset.mem_map.1 h0
    refine mul_ne_zero (Complex.exp_ne_zero _) (leftGammaFactor_ne_zero _ _ ?_) he
    have := abs_le.1 (h x hx)
    simp only [Complex.add_re]
    linarith [this.1]
  · unfold GaussianGammaProductRight
    apply Multiset.prod_ne_zero
    intro h0
    obtain ⟨x, hx, he⟩ := Multiset.mem_map.1 h0
    refine mul_ne_zero (Complex.exp_ne_zero _) (rightGammaFactor_ne_zero _ _ ?_) he
    have := abs_le.1 (h x hx)
    simp only [Complex.add_re]
    linarith [this.2]

end GeneralLinearForms.Proofs₂.GammaFactorNonvanishingFar
