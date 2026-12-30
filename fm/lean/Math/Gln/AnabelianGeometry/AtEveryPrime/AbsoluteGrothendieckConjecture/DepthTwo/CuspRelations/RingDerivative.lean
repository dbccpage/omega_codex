import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.RingDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.DerivativeIdentification
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Filter
  Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ringDerivativeEqLogDerivation_of_leibniz_atEveryPrime (hLeib : senOperatorLeibnizAtEveryPrime p) : ringDerivativeEqLogDerivationAtEveryPrime p := by
  intro hp2 h H a hMod1 k Θ hΘ hΘd Hz W P hHzo hHzH hW exists_place_above₆ f hf
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  set c := sharpRootEpsilonSubOneAtEveryPrime p hp2 k with hcdef
  have hcn : ‖c‖ = torsionPointRadius p k := (existsBoundedActionDerivative_holds_atEveryPrime p hp3 H a _ hMod1).1 k
  have hr0 : 0 < ‖c‖ := by rw [hcn]; exact rho_radius_pos p k
  have hr1 : ‖c‖ < 1 := by rw [hcn]; exact torsionRadius_lt_one k
  have hc : c ≠ 0 := norm_pos_iff.1 hr0
  set r := ‖c‖ with hrdef
  have hI0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateAlgebraProperties_thm ℂ_[p] h
  have hnorm := hI0.1 (fun _ => r) (fun _ => hr0)
  set D := ringDerivativeOperator p c Θ with hD
  have hDmem : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, D F ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
    fun F hF => ringDerivativeOperator_mem hc hΘ hF
  have hDominant_add : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, ∀ G ∈ tateAlgebraEqualRadius ℂ_[p] h r, D (F + G) = D F + D G :=
    fun F hF G hG => ringDerivativeOperator_add hc hΘ hF hG
  have hDsmul : ∀ (b : ℂ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]), D (C b * F) = C b * D F :=
    fun b F => ringDerivativeOperator_smul hc hΘ b F
  have hD0 : D 0 = 0 := by
    have := hDsmul 0 0
    simpa using this
  have hDleib : ∀ F ∈ tateAlgebraEqualRadius ℂ_[p] h r, ∀ G ∈ tateAlgebraEqualRadius ℂ_[p] h r,
      D (F * G) = D F * G + F * D G := by
    intro F hF G hG
    have hL := hLeib hp2 H a _ hMod1 k Θ hΘ hΘd Θ hΘ hΘd (seriesScaledCoords p c F)
      (seriesScaledCoords p c G) (seriesScaledCoords p c (F * G)) (seriesScaledCoords_c0 hc hF)
      (seriesScaledCoords_c0 hc hG) (seriesScaledCoords_c0 hc ((tateAlgebraEqualRadius ℂ_[p] h r).mul_mem hF hG))
      (by funext i; rw [sequenceToTateSeries_seriesScaledCoords hc, sequenceToTateSeries_seriesScaledCoords hc, sequenceToTateSeries_seriesScaledCoords hc])
    have := congrFun hL 0
    beta_reduce at this
    rw [sequenceToTateSeries_seriesScaledCoords hc, sequenceToTateSeries_seriesScaledCoords hc] at this
    exact this
  have hDiff : ∀ x y, hasSenDerivAt p Hz W x y →
      D (logLinearForm p x) = logLinearForm p (P *ᵥ x) := by
    intro x y hxy
    have hy : y = infiniteMatrixMulVec p P x := exists_place_above₆.1 x y (tendstoZeroCofinite_fin x) hxy
    have hT := hasSenDerivAt_seriesScaledCoords_logLinearForm hc hr1 hHzH hW hxy
    have h1 := hΘd.1 _ _ (seriesScaledCoords_c0 hc (logLinearForm_mem hr0 hr1 x))
      (by rw [rescaledActionMatrix_eq_twistedSubstMatrix_atEveryPrime]; exact hT)
    show sequenceToTateSeries c (infiniteMatrixMulVec p Θ (seriesScaledCoords p c (logLinearForm p x))) 0 = _
    rw [← h1, sequenceToTateSeries_seriesScaledCoords hc, hy]
    congr 1
    funext i
    simp [infiniteMatrixMulVec, tsum_fintype, Matrix.mulVec, dotProduct]
  have hSadd : ∀ x y : Fin h → ℂ_[p], D (logLinearForm p x) = logLinearForm p (P *ᵥ x) →
      D (logLinearForm p y) = logLinearForm p (P *ᵥ y) →
      D (logLinearForm p (x + y)) = logLinearForm p (P *ᵥ (x + y)) := by
    intro x y hx hy
    rw [logLinearForm_add, hDominant_add _ (logLinearForm_mem hr0 hr1 x) _ (logLinearForm_mem hr0 hr1 y),
      hx, hy, Matrix.mulVec_add, logLinearForm_add]
  have hSsmul : ∀ (b : ℂ_[p]) (x : Fin h → ℂ_[p]), D (logLinearForm p x) = logLinearForm p (P *ᵥ x) →
      D (logLinearForm p (b • x)) = logLinearForm p (P *ᵥ (b • x)) := by
    intro b x hx
    rw [logLinearForm_smul, hDsmul, hx, Matrix.mulVec_smul, logLinearForm_smul]
  have hS0 : D (logLinearForm p (0 : Fin h → ℂ_[p])) = logLinearForm p (P *ᵥ (0 : Fin h → ℂ_[p])) := by
    rw [Matrix.mulVec_zero, logLinearForm_zero, hD0]
  set KL := logLinearFormBound (p := p) h r with hKL
  set KP := ∑ a, ∑ j, ‖P a j‖ with hKP
  have hKL0 : 0 ≤ KL := logLinearFormBound_nonneg h r
  have hKP0 : 0 ≤ KP := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTh0 : 0 ≤ matrixSupNorm Θ := matrixSupNorm_nonneg _
  have hall : ∀ x : Fin h → ℂ_[p], D (logLinearForm p x) = logLinearForm p (P *ᵥ x) := by
    intro x
    have hΔmem : D (logLinearForm p x) - logLinearForm p (P *ᵥ x) ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
      sub_mem (hDmem _ (logLinearForm_mem hr0 hr1 x)) (logLinearForm_mem hr0 hr1 _)
    have hle : ∀ ε : ℝ, 0 < ε → polyradiusGaussNorm (fun _ : Fin h => r)
        (D (logLinearForm p x) - logLinearForm p (P *ᵥ x)) ≤ (matrixSupNorm Θ * KL + KL * KP) * ε := by
      intro ε hε
      obtain ⟨n, b, u, hu, hlt⟩ := exists_place_above₆.2 x (tendstoZeroCofinite_fin x) ε hε
      have hx' : D (logLinearForm p (∑ l, b l • u l)) = logLinearForm p (P *ᵥ (∑ l, b l • u l)) :=
        Finset.sum_induction _ (fun z => D (logLinearForm p z) = logLinearForm p (P *ᵥ z))
          hSadd hS0 (fun l _ => hSsmul _ _ (by
            obtain ⟨w, hw⟩ := (hu l).2
            exact hDiff _ _ hw))
      set w := x - ∑ l, b l • u l with hwdef
      have hΔ : D (logLinearForm p x) - logLinearForm p (P *ᵥ x) =
          D (logLinearForm p w) - logLinearForm p (P *ᵥ w) := by
        have e1 : logLinearForm p x = logLinearForm p w + logLinearForm p (∑ l, b l • u l) := by
          rw [← logLinearForm_add, hwdef, sub_add_cancel]
        have e2 : P *ᵥ x = P *ᵥ w + P *ᵥ (∑ l, b l • u l) := by
          rw [← Matrix.mulVec_add, hwdef, sub_add_cancel]
        rw [e1, hDominant_add _ (logLinearForm_mem hr0 hr1 _) _ (logLinearForm_mem hr0 hr1 _), hx', e2,
          logLinearForm_add]
        ring
      have hwv : ∀ a, ‖w a‖ ≤ vectorSupNorm p w := fun a => op_le_vnorm (tendstoZeroCofinite_fin w) a
      have hv0 : 0 ≤ vectorSupNorm p w := op_vnorm_nonneg _
      rw [hΔ]
      refine (der_gauss_sub hr0 (hDmem _ (logLinearForm_mem hr0 hr1 w))
        (logLinearForm_mem hr0 hr1 _)).trans (max_le ?_ ?_)
      · calc polyradiusGaussNorm (fun _ : Fin h => r) (D (logLinearForm p w))
            ≤ matrixSupNorm Θ * polyradiusGaussNorm (fun _ : Fin h => r) (logLinearForm p w) :=
              ringDerivativeOperator_bd hc hΘ (logLinearForm_mem hr0 hr1 w)
          _ ≤ matrixSupNorm Θ * (KL * vectorSupNorm p w) :=
              mul_le_mul_of_nonneg_left (logLinearForm_bd hr0 hr1 w hv0 hwv) hTh0
          _ ≤ matrixSupNorm Θ * (KL * ε) := by gcongr
          _ ≤ (matrixSupNorm Θ * KL + KL * KP) * ε := by nlinarith [mul_nonneg hKL0 hKP0]
      · calc polyradiusGaussNorm (fun _ : Fin h => r) (logLinearForm p (P *ᵥ w))
            ≤ KL * (KP * vectorSupNorm p w) :=
              logLinearForm_bd hr0 hr1 _ (mul_nonneg hKP0 hv0) (fun a => norm_mulVec_le_sum_mul_vectorSupNorm P w a)
          _ ≤ KL * (KP * ε) := by gcongr
          _ ≤ (matrixSupNorm Θ * KL + KL * KP) * ε := by nlinarith [mul_nonneg hTh0 hKL0]
    have hg0 : polyradiusGaussNorm (fun _ : Fin h => r)
        (D (logLinearForm p x) - logLinearForm p (P *ᵥ x)) ≤ (matrixSupNorm Θ * KL + KL * KP) * 0 := by
      have ht : Tendsto (fun ε : ℝ => (matrixSupNorm Θ * KL + KL * KP) * ε) (𝓝[>] 0)
          (𝓝 ((matrixSupNorm Θ * KL + KL * KP) * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)
    rw [mul_zero] at hg0
    have hz : polyradiusGaussNorm (fun _ : Fin h => r)
        (D (logLinearForm p x) - logLinearForm p (P *ᵥ x)) = 0 :=
      le_antisymm hg0 (hnorm.1 _ hΔmem).1
    exact sub_eq_zero.1 ((hnorm.1 _ hΔmem).2.1 hz)
  have hDL : ∀ i, D (logOneAddXPadicComplex p i) - logDerivation p P (logOneAddXPadicComplex p i) = 0 := by
    intro i
    have := hall (Pi.single i 1)
    rw [logLinearForm_single] at this
    rw [this, logDerivation_logOneAddX, sub_self]
  have hEB0 : 0 ≤ logDerivationBound P r := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (norm_nonneg _) (polyradiusGaussNorm_nonneg _ _)) hr0.le
  have hδ := bounded_derivation_eq_zero_of_coordinates hr0 hr1 (fun F => D F - logDerivation p P F)
    (fun F hF => sub_mem (hDmem F hF) (logDerivation_mem_tateAlgebra hr0 hr1 P hF))
    (fun F hF G hG => by
      rw [hDominant_add F hF G hG, logDerivation_add]
      ring)
    (fun b F _ => by
      rw [hDsmul, logDerivation_C_mul]
      ring)
    ⟨matrixSupNorm Θ + logDerivationBound P r, fun F hF => by
      refine (der_gauss_sub hr0 (hDmem F hF) (logDerivation_mem_tateAlgebra hr0 hr1 P hF)).trans
        (max_le ?_ ?_)
      · have := ringDerivativeOperator_bd hc hΘ hF
        nlinarith [polyradiusGaussNorm_nonneg (fun _ : Fin h => r) F]
      · have := gaussNorm_logDerivation_le hr0 hr1 P hF
        nlinarith [polyradiusGaussNorm_nonneg (fun _ : Fin h => r) F]⟩
    (fun F hF G hG => by
      rw [hDleib F hF G hG, logDerivation_leibniz]
      ring)
    (fun k => logOneAddXPadicComplex p k) (fun k => logOneAddX_mem_tateAlgebra p hr0.le hr1 k) isUnit_jacobian_det_logOneAddX hDL
  have hF := sequenceToTateSeries_mem c hc hf 0
  have hδF := hδ _ hF
  have hDF : D (sequenceToTateSeries c f 0) = sequenceToTateSeries c (infiniteMatrixMulVec p Θ f) 0 := by
    show sequenceToTateSeries c (infiniteMatrixMulVec p Θ (seriesScaledCoords p c (sequenceToTateSeries c f 0))) 0 = _
    rw [seriesScaledCoords_sequenceToTateSeries hc]
  rw [← hDF]
  exact sub_eq_zero.1 hδF

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
