import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.TorsionSubstitution

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J
  AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem exists_common_radius_lt_one {h : ℕ} (z w : Fin h → ℂ_[p]) (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (∀ i, ‖z i‖ ≤ r) ∧ ∀ i, ‖w i‖ ≤ r := by
  classical
  obtain ⟨r, hr0, hr1, hr⟩ := tay_rad (fun i => if ‖z i‖ ≤ ‖w i‖ then w i else z i)
    (fun i => by split_ifs <;> simp_all)
  refine ⟨r, hr0, hr1, fun i => ?_, fun i => ?_⟩
  · have := hr i
    split_ifs at this with hh
    · exact hh.trans this
    · exact this
  · have := hr i
    split_ifs at this with hh
    · exact this
    · exact (le_of_lt (not_le.mp hh)).trans this

theorem actionSubst_eq_galoisSubst {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    latticeActionSubst p act σ f = AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p (fun τ => Matrix.of (latticeActionMatrixEntry p act τ)) σ f := rfl

theorem eval_galoisSubst_eq_eval_comp {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) (z : Fin h → ℂ_[p]) (hz1 : ∀ i, ‖z i‖ < 1)
    (hw1 : ∀ i, ‖padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) 0‖ < 1) (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ f) 0 =
      padicSeriesTaylorCoeff p (fun i => padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) 0) f 0 := by
  classical
  set w : Fin h → ℂ_[p] := fun i => padicSeriesTaylorCoeff p z (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) 0 with hwdef
  obtain ⟨r, hr0, hr1, hzr, hwr⟩ := exists_common_radius_lt_one z w hz1 hw1
  set S : Fin h → MvPowerSeries (Fin h) ℂ_[p] :=
    AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver (rankOneBaseCp p).ι (a σ) with hSdef
  have hmapsub : ∀ f : padicIntMvPowerSeries p h, MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ f) =
      subst S (MvPowerSeries.map (rankOneBaseCp p).ι f) :=
    fun f => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.map_galoisSubst_eq_subst (rankOneBaseCp p).ι a σ f
  have hS0 : ∀ i, constantCoeff (S i) = 0 := fun i => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.matrixSubstSeriesOver_const _ _ i
  have hS : HasSubst S := hasSubst_of_constantCoeff_zero hS0
  have hSX : ∀ i, S i = MvPowerSeries.map (rankOneBaseCp p).ι (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst p a σ (X i)) := fun i => by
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
  have hcz : ∀ i, constantCoeff (φ (X i)) = w i := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply, hφc, subst_X hS, hSX, ← taylorSeries_apply_eq_taylorCoeffAt]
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
        exact hwr i }
  have hF : MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (polydisc_tay_int f)
  have hid := tateAlg_tay_id hφ hF 0
  have hbox : multiIndicesDegreeLe h (multiIndexTotalDegree (0 : Fin h →₀ ℕ)) = {0} := by
    ext I
    rw [mem_multiIndicesDegreeLe_iff, Finset.mem_singleton]
    constructor
    · intro hI
      have h0 : multiIndexTotalDegree (0 : Fin h →₀ ℕ) = 0 := by
        rw [multiIndexTotalDegree_eq_sum]
        simp
      exact eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
    · rintro rfl
      exact le_rfl
  rw [hbox, Finset.sum_singleton] at hid
  have hw' : (fun i => constantCoeff (φ (X i))) = w := funext hcz
  rw [hw'] at hid
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, coeff_one,
    ↓reduceIte, mul_one] at hid
  rw [taylorSeries_apply_eq_taylorCoeffAt, hmapsub, taylorSeries_apply_eq_taylorCoeffAt]
  exact (hφc _ 0).symm.trans hid

theorem eval_actionSubst_eq_eval_comp {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (σ : padicInertiaSubgroup p) (z : Fin h → ℂ_[p]) (hz1 : ∀ i, ‖z i‖ < 1)
    (hw1 : ∀ i, ‖padicSeriesTaylorCoeff p z (latticeActionSubst p act σ (X i)) 0‖ < 1) (f : padicIntMvPowerSeries p h) :
    padicSeriesTaylorCoeff p z (latticeActionSubst p act σ f) 0 =
      padicSeriesTaylorCoeff p (fun i => padicSeriesTaylorCoeff p z (latticeActionSubst p act σ (X i)) 0) f 0 :=
  eval_galoisSubst_eq_eval_comp (fun τ => Matrix.of (latticeActionMatrixEntry p act τ)) σ z hz1 hw1 f

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
