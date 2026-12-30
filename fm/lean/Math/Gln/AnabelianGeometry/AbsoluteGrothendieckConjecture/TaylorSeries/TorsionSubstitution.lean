import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem sub_tzC {h : ℕ} (z : Fin h → ℂ_[p]) (c : ℂ_[p]) (K : Fin h →₀ ℕ) :
    taylorCoeffAt z (C c) K = coeff K (C c : MvPowerSeries (Fin h) ℂ_[p]) := by
  classical
  rw [← monomial_zero_eq_C_apply, taylorCoeffAt_monomial₂]
  by_cases hK : K = 0
  · subst hK
    simp [translatedMonomial]
  · simp only [translatedMonomial, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
    rw [coeff_one, coeff_monomial, if_neg hK, if_neg hK, mul_zero]

theorem sub_main {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (n : ℕ) (z : Fin h → ℂ_[p]) (hz : ∀ i, (1 + z i) ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : σ ∈ congruenceLevelSet p act n) (f : padicIntMvPowerSeries p h) :
    taylorShift p z (latticeActionSubst p act σ f) =
      MvPowerSeries.subst (shiftedActionSeries p act σ z) (taylorShift p z f) := by
  classical
  have hz1 := sub_root_norm n z hz
  obtain ⟨r, hr0, hr1, hzr⟩ := tay_rad z hz1
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (latticeActionMatrixEntry p act σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (latticeActionSubst p act σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι (latticeActionMatrixEntry p act) σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, S i = MvPowerSeries.map (rankOneBaseCp p).ι (latticeActionSubst p act σ (X i)) := fun i => by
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
  have hφX : ∀ i, φ (X i) = taylorShift p z (latticeActionSubst p act σ (X i)) := fun i => by
    ext K
    rw [hφc, subst_X hS, hSX, polydisc_tay_coeff]
  have hcz : ∀ i, constantCoeff (φ (X i)) = z i := fun i => by
    have := sub_psi_const act n z hz σ hσ i
    unfold shiftedActionSeries at this
    rw [map_sub, constantCoeff_C, sub_eq_zero] at this
    rw [hφX]
    exact this
  have hpsi : ∀ i, centeredImageVar φ i = shiftedActionSeries p act σ z i := fun i => by
    unfold centeredImageVar shiftedActionSeries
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
  have hF : MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int f)
  have hψ : HasSubst (shiftedActionSeries p act σ z) :=
    hasSubst_of_constantCoeff_zero (sub_psi_const act n z hz σ hσ)
  ext K
  have hid := tateAlg_tay_id hφ hF K
  rw [polydisc_tay_coeff, hmapsub, ← hφc, hid, coeff_subst hψ,
    finsum_eq_sum_of_support_subset (s := multiIndicesDegreeLe h (multiIndexTotalDegree K))]
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [smul_eq_mul, polydisc_tay_coeff, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hz' : (fun i => constantCoeff (φ (X i))) = z := funext hcz
    rw [hz']
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hpsi]
    rfl
  · intro d hd
    rw [Finset.mem_coe, mem_multiIndicesDegreeLe_iff]
    by_contra hlt
    simp only [Function.mem_support, ne_eq] at hd
    apply hd
    have hv := centeredImageMonomial_van (φ := φ) (I := d) (K := K) (by omega)
    unfold centeredImageMonomial at hv
    simp only [hpsi] at hv
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hv, smul_zero]

theorem P4_proof : freeRankOneTaylorStatementB p := fun _ act _ _ _ n z hz σ hσ =>
  ⟨fun i => sub_psi_const act n z hz σ hσ i, fun f => sub_main act n z hz σ hσ f⟩

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
