import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Action.DifferentiableVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)

abbrev logEulerDeriv (f : (rankOneBaseCp p).PS) : (rankOneBaseCp p).PS :=
  (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f

theorem logEulerDeriv_mulVec {R : ℕ} (A : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS)
    (x : Fin R → (rankOneBaseCp p).PS) :
    (fun i => logEulerDeriv hp3 (A.mulVec x i)) =
      (A.map (logEulerDeriv hp3)).mulVec x + A.mulVec (fun i => logEulerDeriv hp3 (x i)) := by
  funext i
  simp only [logEulerDeriv, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply]
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem logEulerDeriv_add (f g : (rankOneBaseCp p).PS) :
    logEulerDeriv hp3 (f + g) = logEulerDeriv hp3 f + logEulerDeriv hp3 g := by
  simp only [logEulerDeriv, map_add, mul_add]

theorem logEulerDeriv_int_mem (f : padicIntSeries p) {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) :
    logEulerDeriv hp3 (MvPowerSeries.map (rankOneBaseCp p).ι f) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  have he : (multFormalGroupFunctions p hp3).ds (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι ((1 + X 0) * pderiv (R := ℤ_[p]) 0 f) := by
    show AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation (MvPowerSeries.map (rankOneBaseCp p).ι f : MvPowerSeries (Fin 1) ℂ_[p]) =
      (MvPowerSeries.map (rankOneBaseCp p).ι ((1 + X 0) * pderiv (R := ℤ_[p]) 0 f) : MvPowerSeries (Fin 1) ℂ_[p])
    rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply, map_mul, map_add, map_one, map_X]
    congr 1
    ext n
    rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_one, map_natCast]
  refine Subring.mul_mem _ ((multFormalGroupFunctions p hp3).leafCoord_mem r hr) ?_
  rw [he]
  exact (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one _ r hr0.le hr1).1

theorem cm_gauss_zero {r : ℝ} (hr0 : 0 < r) {f : (rankOneBaseCp p).PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r)
    (h : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f ≤ 0) : f = 0 := by
  ext t
  rw [map_zero]
  have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hf t
  have hpos : 0 < t.prod ((fun _ : Fin (rankOneBaseCp p).g => r) · ^ ·) :=
    Finset.prod_pos fun i _ => pow_pos hr0 _
  have : ‖coeff t f‖ * t.prod ((fun _ : Fin (rankOneBaseCp p).g => r) · ^ ·) ≤ 0 := h1.trans h
  have h2 : ‖coeff t f‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    linarith
  exact norm_le_zero_iff.mp h2

theorem pinnedOperatorCommutes_holds : pinnedOperatorCommutes := by
  intro p _ hp3 R H0 H U T r hG _ hHH0 hr hT hPin τ hτ
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  set Y := multFormalGroupFunctions p hp3 with hY
  set A := senCocycleMatrixCp p U τ with hA
  set M : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
    A * T.map (Y.act τ) - (A.map (logEulerDeriv hp3) + T * A) with hM
  have hkey : ∀ v w, hasSenDerivative₂ p hp3 r H U v w → M.mulVec (fun i => Y.act τ (v i)) = 0 := by
    intro v w hd
    have h1 := hPin.1 v w hd
    have h2 := hPin.1 _ _ (cm_diff_conj hp3 hG hHH0 hr0 hr1 hτ hd)
    set x : Fin R → (rankOneBaseCp p).PS := fun i => Y.act τ (v i) with hx
    have hrv : senSemilinearAction p hp3 U τ v = A.mulVec x := rfl
    have hrw : senSemilinearAction p hp3 U τ w =
        A.mulVec ((fun i => logEulerDeriv hp3 (x i)) + (T.map (Y.act τ)).mulVec x) := by
      show A.mulVec (fun i => Y.act τ (w i)) = _
      congr 1
      rw [h1]
      funext i
      simp only [Pi.add_apply]
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_add, cm_act_D]
      congr 1
      exact congrFun (cm_act_mulVec hp3 τ T v) i
    rw [hrw, hrv] at h2
    have h3 : (fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (A.mulVec x i)) =
        (A.map (logEulerDeriv hp3)).mulVec x + A.mulVec (fun i => logEulerDeriv hp3 (x i)) :=
      logEulerDeriv_mulVec hp3 A x
    have h4 : A.mulVec ((fun i => logEulerDeriv hp3 (x i)) + (T.map (Y.act τ)).mulVec x) =
        ((A.map (logEulerDeriv hp3)).mulVec x + A.mulVec (fun i => logEulerDeriv hp3 (x i))) +
          T.mulVec (A.mulVec x) := by
      rw [h2]
      funext i
      simp only [Pi.add_apply]
      rw [congrFun h3 i]
      rfl
    rw [Matrix.mulVec_add] at h4
    rw [hM, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h5 : A.mulVec ((T.map (Y.act τ)).mulVec x) =
        (A.map (logEulerDeriv hp3)).mulVec x + T.mulVec (A.mulVec x) := by
      have := h4
      rw [add_comm ((A.map (logEulerDeriv hp3)).mulVec x), add_assoc] at this
      exact add_left_cancel this
    rw [h5, sub_self]
  have hAm : ∀ i j, A i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i j =>
    (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U τ i j) r hr0.le hr1).1
  have hTm : ∀ i j, T.map (Y.act τ) i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i j =>
    (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y τ hr0 hr1 (hT i j)).1
  have hMm : ∀ i j, M i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
    intro i j
    rw [hM]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    refine Subring.sub_mem _ (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hAm i k) (hTm k j))
      (Subring.add_mem _ (logEulerDeriv_int_mem hp3 (U τ i j) hr)
        (Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hT i k) (hAm k j)))
  set B : ℝ := ∑ i, ∑ j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (M i j) with hB
  have hgn : ∀ f : (rankOneBaseCp p).PS, 0 ≤ polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f :=
    fun f => AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ f
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgn _
  have hBM : ∀ i j, polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (M i j) ≤ B := by
    intro i j
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hgn (M i j))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (M i j))
      (fun j _ => hgn _) (Finset.mem_univ j)
  have hcol : ∀ j, M.mulVec (Pi.single j 1) = 0 := by
    intro j
    set e : Fin R → (rankOneBaseCp p).PS := Pi.single j 1 with he
    have hem : ∀ i, e i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
      intro i
      rw [he]
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact Subring.one_mem _
      · rw [Pi.single_eq_of_ne hij]; exact Subring.zero_mem _
    set z : Fin R → (rankOneBaseCp p).PS := fun i => Y.act τ⁻¹ (e i) with hz
    have hzm : ∀ i, z i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i =>
      (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y τ⁻¹ hr0 hr1 (hem i)).1
    have hez : ∀ i, Y.act τ (z i) = e i := by
      intro i
      rw [hz]
      simp only
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_act, mul_inv_cancel, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_one]
    have hMem : ∀ i, M.mulVec e i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
      (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ r hr0.le M B hB0 hMm hBM e hem).1
    have hsmall : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r (M.mulVec e) ≤ B * ε := by
      intro ε hε
      obtain ⟨k, a, u, hu, hlt⟩ := hPin.2 z hzm ε hε
      choose wl hwl using hu
      set s : Fin R → (rankOneBaseCp p).PS := fun i => ∑ l, MvPowerSeries.C (a l) * u l i with hs
      have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun l i => (hwl l).1 i
      have hsm : ∀ i, s i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i =>
        Subring.sum_mem _ fun l _ => Subring.mul_mem _ (cm_tate_C r _) (hum l i)
      set x : Fin R → (rankOneBaseCp p).PS := fun i => Y.act τ (s i) with hxd
      have hx : x = ∑ l, (MvPowerSeries.C (τ • a l) : (rankOneBaseCp p).PS) •
          (fun i => Y.act τ (u l i)) := by
        funext i
        rw [hxd, hs]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply Y, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply,
          AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.powerSeries_act_C]
        rfl
      have hMx : M.mulVec x = 0 := by
        rw [hx, Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hkey (u l) (wl l) (hwl l), smul_zero]
      have hex : e - x = fun i => Y.act τ (z i - s i) := by
        funext i
        rw [Pi.sub_apply, ← AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply Y, map_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply,
          AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.seriesActionHom_apply, hez]
      have hdm : ∀ i, z i - s i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun i =>
        Subring.sub_mem _ (hzm i) (hsm i)
      have hexm : ∀ i, (e - x) i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := by
        intro i
        rw [hex]
        exact (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y τ hr0 hr1 (hdm i)).1
      have hvn : vectorGaussNorm r (e - x) ≤ ε := by
        rw [hex]
        refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ hε.le _ fun i => ?_
        refine (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y τ hr0 hr1 (hdm i)).2.trans ?_
        refine le_trans ?_ hlt.le
        exact AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r (fun i => z i - s i) i
      have hMe : M.mulVec e = M.mulVec (e - x) := by
        rw [Matrix.mulVec_sub, hMx, sub_zero]
      rw [hMe]
      have hb := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ r hr0.le M B hB0 hMm hBM (e - x) hexm
      exact hb.2.trans (mul_le_mul_of_nonneg_left hvn hB0)
    have hzero : vectorGaussNorm r (M.mulVec e) ≤ 0 := by
      by_contra hc
      push Not at hc
      set a := vectorGaussNorm r (M.mulVec e)
      have h := hsmall (a / (2 * (B + 1))) (div_pos hc (by linarith))
      have : B * (a / (2 * (B + 1))) < a := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    funext i
    exact cm_gauss_zero hr0 (hMem i)
      ((AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r (M.mulVec e) i).trans hzero)
  have hM0 : M = 0 := by
    ext i j
    have := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct_single, mul_one, Pi.zero_apply] at this
    rw [this]
    rfl
  rw [hM] at hM0
  exact sub_eq_zero.mp hM0

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
