import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem ev0_eq {h : ℕ} (f : MvPowerSeries (Fin h) ℂ_[p]) :
    evalCpPowerSeries p 0 f = coeff 0 f := by
  unfold evalCpPowerSeries
  rw [tsum_eq_single 0]
  · simp
  · intro M hM
    obtain ⟨k, hk⟩ : ∃ k, M k ≠ 0 := by
      by_contra hc
      exact hM (Finsupp.ext fun k => by_contra fun hk => hc ⟨k, hk⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [zero_pow hk]), mul_zero]

theorem coeff_zero_invariantDerivation {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    coeff 0 (invariantDerivationPadicComplex p i f) = coeff (Finsupp.single i 1) f := by
  unfold invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_pderiv]
  simp

theorem coeff_senMatrixSeries {h R : ℕ} (c : ℂ_[p])
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (i j : Fin R) (M : Fin h →₀ ℕ) :
    coeff M (senMatrixSeries p c Th i j) = Th (i, M) (j, 0) * (c ^ M.degree)⁻¹ := rfl

theorem oneSubSenMatrixAtZero_holds : oneSubSenMatrixAtZero p := by
  intro h R c Th y
  have hd0 : (0 : Fin h →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
  constructor
  · ext i j
    simp only [seriesMatrixEval, Matrix.of_apply, ev0_eq, oneSubSenMatrix, Matrix.sub_apply, map_sub,
      senMatrixConstTerm, coeff_senMatrixSeries, hd0, pow_zero, inv_one, mul_one]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [coeff_one]
  · ext i j
    simp only [seriesMatrixEval, Matrix.of_apply, ev0_eq, directionalDerivationMatrix, directionalDerivation, map_sum, map_smul,
      coeff_zero_invariantDerivation, oneSubSenMatrix, Matrix.sub_apply, firstOrderMatrixCombination, Matrix.neg_apply, Matrix.sum_apply,
      Matrix.smul_apply, senMatrixLinearCoeff, smul_eq_mul]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sub, coeff_senMatrixSeries, Finsupp.degree_single, pow_one, Matrix.one_apply]
    have h1 : coeff (Finsupp.single l 1)
        (if i = j then (1 : MvPowerSeries (Fin h) ℂ_[p]) else 0) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [h1, div_eq_mul_inv]
    ring

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
