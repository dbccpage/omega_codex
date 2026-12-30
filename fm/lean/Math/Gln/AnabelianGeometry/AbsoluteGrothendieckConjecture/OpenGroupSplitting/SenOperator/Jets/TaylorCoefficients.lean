import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.LevelSubstitution

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.GaussPointSenTheory.J
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem semilinearSeriesAction_eq_subst {h : ℕ} (act : OpenInertiaAction p h)
    (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) :
    semilinearSeriesAction₂ p act σ f = subst (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ (X i)))
      (fun I => σ • coeff I f : padicComplexPowerSeries p h) := by
  unfold semilinearSeriesAction₂
  congr 1
  funext i
  rw [openActionSubst_X]

theorem semilinearSeriesAction_mem_gaussNorm_le {h : ℕ} (act : OpenInertiaAction p h)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (σ : padicInertiaSubgroup p) {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    semilinearSeriesAction₂ p act σ f ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      polyradiusGaussNorm (fun _ : Fin h => r) (semilinearSeriesAction₂ p act σ f) ≤ polyradiusGaussNorm (fun _ : Fin h => r) f := by
  classical
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (openActionMatrixEntry p act σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι (openActionMatrixEntry p act) σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, S i = MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ (X i)) := fun i => by
    rw [hmapsub, map_X, subst_X hS]
  have hSint : ∀ i t, ‖coeff t (S i)‖ ≤ 1 := fun i t => by
    rw [hSX]
    exact polydisc_tay_int _ t
  have hSR : ∀ i, IsRestricted (fun _ : Fin h => r) (S i) := fun i =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (hSint i)
  have hSG : ∀ i, polyradiusGaussNorm (fun _ : Fin h => r) (S i) ≤ r := fun i => by
    refine polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le hr0.le fun t => ?_
    by_cases ht : multiIndexTotalDegree t = 0
    · have ht0 : t = 0 := eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
      subst ht0
      rw [coeff_zero_eq_constantCoeff_apply, hS0, norm_zero, zero_mul]
      exact hr0.le
    · calc ‖coeff t (S i)‖ * r ^ multiIndexTotalDegree t ≤ 1 * r :=
            mul_le_mul (hSint i t) (pow_le_of_le_one hr0.le hr1.le ht) (by positivity)
              zero_le_one
        _ = r := one_mul r
  have hE : semilinearSeriesAction₂ p act σ f = subst S (fun I => σ • coeff I f : padicComplexPowerSeries p h) := by
    rw [semilinearSeriesAction_eq_subst]
    congr 1
    funext i
    exact (hSX i).symm
  have h2 := AbsoluteGrothendieck.MultivariableSenOperator.Leaf.subst_gauss (fun _ => r) (fun _ => hr0) (fun _ => r)
      (fun _ => hr0) hS0 hSR hSG (a_smul_mem σ hf)
  rw [hE]
  exact ⟨h2.1, h2.2.trans (a_smul_gauss σ hf)⟩

theorem taylorCoeffAt_action_eq_sum {h : ℕ} (act : OpenInertiaAction p h)
    {n : ℕ} (hn : 1 ≤ n) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hzr : ∀ i, ‖z i‖ ≤ r) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ inertiaCongruenceLevelSet p act n) {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r)
    (K : Fin h →₀ ℕ) :
    taylorCoeffAt z (semilinearSeriesAction₂ p act σ f) K = ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree K),
      (σ • taylorCoeffAt z f I) * coeff K (∏ i, translatedActionSeries p act σ z i ^ (I i)) := by
  classical
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (openActionMatrixEntry p act σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι (openActionMatrixEntry p act) σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, S i = MvPowerSeries.map (rankOneBaseCp p).ι (openActionSubst p act σ (X i)) := fun i => by
    rw [hmapsub, map_X, subst_X hS]
  have hSint : ∀ i t, ‖coeff t (S i)‖ ≤ 1 := fun i t => by
    rw [hSX]
    exact polydisc_tay_int _ t
  have hSR : ∀ i, IsRestricted (fun _ : Fin h => r) (S i) := fun i =>
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (hSint i)
  have hSG : ∀ i, polyradiusGaussNorm (fun _ : Fin h => r) (S i) ≤ r := fun i => by
    refine polyradiusGaussNorm_le_of_norm_coeff_mul_pow_le hr0.le fun t => ?_
    by_cases ht : multiIndexTotalDegree t = 0
    · have ht0 : t = 0 := eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
      subst ht0
      rw [coeff_zero_eq_constantCoeff_apply, hS0, norm_zero, zero_mul]
      exact hr0.le
    · calc ‖coeff t (S i)‖ * r ^ multiIndexTotalDegree t ≤ 1 * r :=
            mul_le_mul (hSint i t) (pow_le_of_le_one hr0.le hr1.le ht) (by positivity)
              zero_le_one
        _ = r := one_mul r
  have hsub : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, subst S F ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      polyradiusGaussNorm (fun _ : Fin h => r) (subst S F) ≤ polyradiusGaussNorm (fun _ : Fin h => r) F :=
    fun F hF => AbsoluteGrothendieck.MultivariableSenOperator.Leaf.subst_gauss (fun _ => r) (fun _ => hr0) (fun _ => r)
      (fun _ => hr0) hS0 hSR hSG hF
  let φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin h) ℂ_[p] :=
    fun F K => taylorCoeffAt z (subst S F) K
  have hφc : ∀ F K, coeff K (φ F) = taylorCoeffAt z (subst S F) K := fun F K => rfl
  have hφX : ∀ i, φ (X i) = taylorShift p z (openActionSubst p act σ (X i)) := fun i => by
    ext K
    rw [hφc, subst_X hS, hSX, polydisc_tay_coeff]
  have hcz : ∀ i, constantCoeff (φ (X i)) = z i := fun i => by
    have := constantCoeff_translatedActionSeries act n z hz σ hσ i
    unfold translatedActionSeries at this
    rw [map_sub, constantCoeff_C, sub_eq_zero] at this
    rw [hφX]
    exact this
  have hpsi : ∀ i, centeredImageVar φ i = translatedActionSeries p act σ z i := fun i => by
    unfold centeredImageVar translatedActionSeries
    rw [hcz, hφX]
  have hφ : PowerSeriesMapHypotheses r φ :=
    { r_pos := hr0
      r_lt := hr1
      add := fun F hF F' hF' => by
        ext K
        rw [map_add, hφc, hφc, hφc, subst_add hS,
          taylorCoeffAt_add hr0 hzr (hsub F hF).1 (hsub F' hF').1 K]
      mul := fun F hF F' hF' => by
        ext K
        rw [coeff_mul, hφc, subst_mul hS, taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hzr (hsub F hF).1 (hsub F' hF').1 K]
        rfl
      map_C := fun c => by
        ext K
        rw [hφc, subst_C, sub_tzC]
      const_le := fun F hF => by
        rw [← coeff_zero_eq_constantCoeff_apply, hφc]
        have h1 := norm_taylorCoeffAt_le hr0 hzr (hsub F hF).1 0
        have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by
          rw [multiIndexTotalDegree_eq_sum]
          simp
        rw [h0, pow_zero, div_one] at h1
        exact h1.trans (hsub F hF).2
      z_le := fun i => by
        rw [hcz i]
        exact hzr i }
  have hσf := a_smul_mem σ hf
  have hE : semilinearSeriesAction₂ p act σ f = subst S (fun I => σ • coeff I f : padicComplexPowerSeries p h) := by
    rw [semilinearSeriesAction_eq_subst]
    congr 1
    funext i
    exact (hSX i).symm
  have hid := tateAlg_tay_id hφ hσf K
  have hz' : (fun i => constantCoeff (φ (X i))) = z := funext hcz
  have hcalc : taylorCoeffAt z (semilinearSeriesAction₂ p act σ f) K =
      coeff K (φ (fun I => σ • coeff I f : padicComplexPowerSeries p h)) := by
    rw [hE]
    rfl
  rw [hcalc, hid, hz']
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [taylorCoeffAt_smul_coeff hr0 hzr σ (a_fix_z hn hz σ hσ.1) hf I]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hpsi]
  rfl

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
