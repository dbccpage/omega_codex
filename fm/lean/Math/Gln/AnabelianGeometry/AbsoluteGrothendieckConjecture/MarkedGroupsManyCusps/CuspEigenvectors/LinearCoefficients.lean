import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.CuspIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ProjectorRank
namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_seriesToPadicComplex {h : ℕ} (M : Fin h →₀ ℕ) (f : padicIntMvPowerSeries p h) :
    coeff M (seriesToPadicComplex p f) = (rankOneBaseCp p).ι (coeff M f) := rfl

theorem coeff_zero_oneSubSenMatrix {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (k j : Fin R) : coeff 0 (oneSubSenMatrix p c Th k j) = (1 - senMatrixConstTerm p Th) k j := by
  have := congrFun (congrFun (oneSubSenMatrixAtZero_holds p h R c Th 0).1 k) j
  simpa [seriesMatrixEval, ev0_eq] using this

theorem coeff_single_oneSubSenMatrix {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (l : Fin h) (k j : Fin R) :
    coeff (Finsupp.single l 1) (oneSubSenMatrix p c Th k j) = -senMatrixLinearCoeff p c Th l k j := by
  simp only [oneSubSenMatrix, Matrix.sub_apply, senMatrixLinearCoeff]
  rw [map_sub, coeff_senMatrixSeries, Finsupp.degree_single, pow_one, Matrix.one_apply]
  have h1 : coeff (Finsupp.single l 1)
      (if k = j then (1 : MvPowerSeries (Fin h) ℂ_[p]) else 0) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [h1, div_eq_mul_inv]
  ring

theorem coeff_zero_mul_mvPowerSeries {h : ℕ} (f g : MvPowerSeries (Fin h) ℂ_[p]) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul]

theorem coeff_zero_logDerivation {h : ℕ} (P' : Matrix (Fin h) (Fin h) ℂ_[p]) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    coeff 0 (logDerivation p P' f) = 0 := by
  unfold logDerivation
  simp only [map_sum, map_smul, coeff_zero_mul_mvPowerSeries, pj2_L0, zero_mul, smul_zero, Finset.sum_const_zero]

theorem constant_coeff_of_oneSubSenMatrix_mulVec_eq {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (P' : Matrix (Fin h) (Fin h) ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p])
    (hE : oneSubSenMatrix p c Th *ᵥ v = fun i => logDerivation p P' (v i)) (k : Fin R) :
    ∑ j, (1 - senMatrixConstTerm p Th) k j * coeff 0 (v j) = 0 := by
  have := congrArg (fun v => coeff 0 (v k)) hE
  simp only [Matrix.mulVec, dotProduct, map_sum, coeff_zero_mul_mvPowerSeries, coeff_zero_oneSubSenMatrix, coeff_zero_logDerivation] at this
  exact this

theorem linear_coeff_of_oneSubSenMatrix_mulVec_eq {h R : ℕ} (c : ℂ_[p]) (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (P' : Matrix (Fin h) (Fin h) ℂ_[p]) (v : Fin R → MvPowerSeries (Fin h) ℂ_[p])
    (hE : oneSubSenMatrix p c Th *ᵥ v = fun i => logDerivation p P' (v i)) (l : Fin h) (k : Fin R) :
    ∑ j, (1 - senMatrixConstTerm p Th) k j * coeff (Finsupp.single l 1) (v j) -
        ∑ j, senMatrixLinearCoeff p c Th l k j * coeff 0 (v j) =
      ∑ j, P' l j * coeff (Finsupp.single j 1) (v k) := by
  have := congrArg (fun v => coeff (Finsupp.single l 1) (v k)) hE
  simp only [Matrix.mulVec, dotProduct, map_sum, pj2_coeffMul, coeff_zero_oneSubSenMatrix, coeff_single_oneSubSenMatrix,
    pj2_E1] at this
  rw [← this, Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem vc_c0 {g m : ℕ} (c : Fin m) (j : Fin (g * 2 + m)) :
    coeff 0 (seriesToPadicComplex p (cuspEigenvector p g m c j)) = if j = cu g c then 1 else 0 := by
  rw [coeff_seriesToPadicComplex]
  unfold cuspEigenvector
  by_cases hj : j = cu g c
  · subst hj
    simp [coeff_one]
  · simp [hj, Pi.single_apply]

theorem vc_c1 {g m : ℕ} (c : Fin m) (j l : Fin (g * 2 + m)) :
    coeff (Finsupp.single l 1) (seriesToPadicComplex p (cuspEigenvector p g m c j)) =
      if j = cu g c ∧ l = cu g c then 1 else 0 := by
  rw [coeff_seriesToPadicComplex]
  unfold cuspEigenvector
  by_cases hj : j = cu g c
  · subst hj
    by_cases hl : l = cu g c
    · subst hl
      simp [coeff_one, coeff_X]
    · have : Finsupp.single l 1 ≠ Finsupp.single (cu g c) 1 := by
        intro h; exact hl (Finsupp.single_left_injective one_ne_zero h)
      simp [coeff_one, coeff_X, this, hl]
  · simp [hj, Pi.single_apply]

theorem toC_one_c0 {h : ℕ} : coeff 0 (seriesToPadicComplex p (1 : padicIntMvPowerSeries p h)) = 1 := by
  rw [coeff_seriesToPadicComplex]
  simp [coeff_one]

theorem toC_one_c1 {h : ℕ} (l : Fin h) :
    coeff (Finsupp.single l 1) (seriesToPadicComplex p (1 : padicIntMvPowerSeries p h)) = 0 := by
  rw [coeff_seriesToPadicComplex]
  simp [coeff_one]

end
end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
