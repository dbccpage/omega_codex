import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.BoundedDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LogarithmOfProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleEquivariance

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter
  Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def logLinearForm {h : ℕ} (x : Fin h → ℂ_[p]) : MvPowerSeries (Fin h) ℂ_[p] :=
  ∑ a, C (x a) * logOneAddXPadicComplex p a

variable {p}

theorem tendstoZeroCofinite_fin {h : ℕ} (x : Fin h → ℂ_[p]) : tendstoZeroCofinite p x := by
  unfold tendstoZeroCofinite
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem logLinearForm_mem {h : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x : Fin h → ℂ_[p]) :
    logLinearForm p x ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  Subring.sum_mem _ fun a _ => (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (MvPowerSeries.isRestricted_C _ _)
    (logOneAddX_mem_tateAlgebra p hr0.le hr1 a)

def logLinearFormBound (h : ℕ) (r : ℝ) : ℝ := ∑ a : Fin h, polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p a)

theorem logLinearFormBound_nonneg (h : ℕ) (r : ℝ) : 0 ≤ logLinearFormBound (p := p) h r :=
  Finset.sum_nonneg fun _ _ => polyradiusGaussNorm_nonneg _ _

theorem logLinearForm_bd {h : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (x : Fin h → ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ a, ‖x a‖ ≤ B) :
    polyradiusGaussNorm (fun _ : Fin h => r) (logLinearForm p x) ≤ logLinearFormBound (p := p) h r * B := by
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h
  have hnorm := hI0.1 (fun _ => r) (fun _ => hr0)
  have hmul := hI0.2.1 (fun _ => r) (fun _ => hr0)
  unfold logLinearForm
  refine der_gauss_sum hr0 _ _ (fun a _ => (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem
    (MvPowerSeries.isRestricted_C _ _) (logOneAddX_mem_tateAlgebra p hr0.le hr1 a))
    (mul_nonneg (logLinearFormBound_nonneg h r) hB) fun a _ => ?_
  rw [hmul _ (MvPowerSeries.isRestricted_C _ _) _ (logOneAddX_mem_tateAlgebra p hr0.le hr1 a), hnorm.2.2.1]
  have hLa : polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p a) ≤ logLinearFormBound (p := p) h r :=
    Finset.single_le_sum (f := fun a => polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p a))
      (fun _ _ => polyradiusGaussNorm_nonneg _ _) (Finset.mem_univ a)
  calc ‖x a‖ * polyradiusGaussNorm (fun _ : Fin h => r) (logOneAddXPadicComplex p a)
      ≤ B * logLinearFormBound (p := p) h r :=
        mul_le_mul (hx a) hLa (polyradiusGaussNorm_nonneg _ _) hB
    _ = logLinearFormBound (p := p) h r * B := mul_comm _ _

theorem map_inertia_logOneAddX {h : ℕ} (σ : padicInertiaSubgroup p) (i : Fin h) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (logOneAddXPadicComplex p i) = logOneAddXPadicComplex p i := by
  ext M
  rw [coeff_map, coeff_logOneAddX]
  split_ifs
  · rw [map_div₀, map_pow, map_neg, map_one, map_natCast]
  · exact map_zero _

theorem sum_C_mul_sum_logOneAddX_comm {h : ℕ} (s : Fin h → ℂ_[p]) (t : Fin h → Fin h → ℂ_[p]) :
    (∑ m, C (s m) * ∑ j, C (t m j) * logOneAddXPadicComplex p j : MvPowerSeries (Fin h) ℂ_[p]) =
      ∑ j, C (∑ m, t m j * s m) * logOneAddXPadicComplex p j := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, ← mul_assoc, mul_comm (C (s m)) (C (t m j))]

theorem map_inertia_logLinearForm {h : ℕ} (σ : padicInertiaSubgroup p) (x : Fin h → ℂ_[p]) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (logLinearForm p x) =
      logLinearForm p (fun m => σ • x m) := by
  unfold logLinearForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, MvPowerSeries.map_C, map_inertia_logOneAddX, MulSemiringAction.toRingHom_apply]
  rfl

theorem subst_galoisSubstSeries_logLinearForm {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (x : Fin h → ℂ_[p]) :
    subst (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a σ k)) (logLinearForm p x) =
      ∑ m, C (x m) * ∑ j, C ((rankOneBaseCp p).ι (a σ m j)) * logOneAddXPadicComplex p j := by
  have hS : HasSubst (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a σ k)) :=
    hasSubst_of_constantCoeff_zero (PzC_const _ a σ)
  unfold logLinearForm
  rw [← substAlgHom_apply hS, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, substAlgHom_apply, substAlgHom_apply, subst_C, subst_logOneAddX_eq_sum p a σ m]

theorem semilinearSeriesAction_logLinearForm {h : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (x : Fin h → ℂ_[p]) :
    semilinearSeriesAction (rankOneBaseCp p).ι a σ (logLinearForm p x) =
      logLinearForm p (fun j => ∑ m, (rankOneBaseCp p).ι (a σ m j) * σ • x m) := by
  unfold semilinearSeriesAction
  rw [map_inertia_logLinearForm, subst_galoisSubstSeries_logLinearForm, sum_C_mul_sum_logOneAddX_comm]
  rfl

theorem one_matrix_map_rankOneBaseCp_iota {h : ℕ} :
    (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h)).map (MvPowerSeries.map (rankOneBaseCp p).ι) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem action_seriesScaledCoords_logLinearForm {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (x : Fin h → ℂ_[p]) :
    semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) σ
        (seriesScaledCoords p c (logLinearForm p x)) =
      seriesScaledCoords p c (logLinearForm p (fun j => ∑ m, (rankOneBaseCp p).ι (a σ m j) * σ • x m)) := by
  apply sequenceToTateSeries_inj c hc
  rw [← sequenceToTateSeries_equiv _ a _ c hc σ, one_matrix_map_rankOneBaseCp_iota, Matrix.one_mulVec]
  funext i
  rw [sequenceToTateSeries_seriesScaledCoords hc, sequenceToTateSeries_seriesScaledCoords hc, semilinearSeriesAction_logLinearForm]

theorem seriesScaledCoords_ell_apply {h : ℕ} (c : ℂ_[p]) (x : Fin h → ℂ_[p])
    (b : Fin 1 × (Fin h →₀ ℕ)) :
    seriesScaledCoords p c (logLinearForm p x) b =
      ∑ m, x m * coeff b.2 (logOneAddXPadicComplex p m) * c ^ b.2.degree := by
  unfold seriesScaledCoords logLinearForm
  rw [map_sum, Finset.sum_mul]
  simp only [coeff_C_mul]

theorem vectorSupNorm_seriesScaledCoords {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) {F : MvPowerSeries (Fin h) ℂ_[p]}
    (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h ‖c‖) :
    vectorSupNorm p (seriesScaledCoords p c F) = polyradiusGaussNorm (fun _ : Fin h => ‖c‖) F := by
  rw [← gaussNorm_sequenceToTateSeries_eq_vectorSupNorm hc (seriesScaledCoords_c0 hc hF), sequenceToTateSeries_seriesScaledCoords hc]

theorem hasSenDerivAt_seriesScaledCoords_logLinearForm {h : ℕ} {c : ℂ_[p]} (hc : c ≠ 0) (hc1 : ‖c‖ < 1)
    {H Hz : Subgroup (padicInertiaSubgroup p)} (hHz : Hz ≤ H) {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {W : padicInertiaSubgroup p → Fin h → Fin h → ℂ_[p]} (hW : ∀ σ ∈ Hz, ∀ i j, W σ i j = (rankOneBaseCp p).ι (a σ j i))
    {x y : Fin h → ℂ_[p]} (hxy : hasSenDerivAt p Hz W x y) :
    hasSenDerivAt p H (twistedSubstMatrix (rankOneBaseCp p).ι a (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c)
      (seriesScaledCoords p c (logLinearForm p x)) (seriesScaledCoords p c (logLinearForm p y)) := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨-, Hv, hHvo, hHvz, hfix, hlim⟩ := hxy
  have hrW : ∀ σ ∈ Hz, semilinearMatrixAction p W σ x = fun j => ∑ m, (rankOneBaseCp p).ι (a σ m j) * σ • x m := by
    intro σ hσ
    funext j
    simp only [semilinearMatrixAction, tsum_fintype, hW σ hσ]
  have hrho : ∀ σ ∈ Hz, semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) σ (seriesScaledCoords p c (logLinearForm p x)) =
      seriesScaledCoords p c (logLinearForm p (semilinearMatrixAction p W σ x)) := by
    intro σ hσ
    rw [action_seriesScaledCoords_logLinearForm hc, hrW σ hσ]
  refine ⟨seriesScaledCoords_c0 hc (logLinearForm_mem hc0 hc1 y), Hv, hHvo, hHvz.trans hHz, ?_, ?_⟩
  · intro σ hσ hχ
    rw [hrho σ (hHvz hσ), hfix σ hσ hχ]
  · have key : ∀ σ ∈ Hz, (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a
          (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) σ
          (seriesScaledCoords p c (logLinearForm p x)) b - seriesScaledCoords p c (logLinearForm p x) b) -
          seriesScaledCoords p c (logLinearForm p y) b) =
        seriesScaledCoords p c (logLinearForm p (fun i =>
          (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p W σ x i - x i) - y i)) := by
      intro σ hσ
      rw [hrho σ hσ]
      funext b
      simp only [seriesScaledCoords_ell_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hbd : ∀ σ ∈ Hz, vectorSupNorm p (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (twistedSubstMatrix (rankOneBaseCp p).ι a
          (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h))) c) σ
          (seriesScaledCoords p c (logLinearForm p x)) b - seriesScaledCoords p c (logLinearForm p x) b) -
          seriesScaledCoords p c (logLinearForm p y) b) ≤
        logLinearFormBound (p := p) h ‖c‖ * vectorSupNorm p (fun i =>
          (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p W σ x i - x i) - y i) := by
      intro σ hσ
      rw [key σ hσ, vectorSupNorm_seriesScaledCoords hc (logLinearForm_mem hc0 hc1 _)]
      exact logLinearForm_bd hc0 hc1 _ (op_vnorm_nonneg _)
        (fun i => by
          have := op_le_vnorm (tendstoZeroCofinite_fin (fun i =>
            (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p W σ x i - x i) - y i)) i
          exact this)
    have ht := hlim.const_mul (logLinearFormBound (p := p) h ‖c‖)
    rw [mul_zero] at ht
    refine squeeze_zero' (Filter.Eventually.of_forall fun σ => op_vnorm_nonneg _) ?_ ht
    exact eventually_nhdsWithin_of_forall fun σ hσ => hbd σ (hHvz hσ.1)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
