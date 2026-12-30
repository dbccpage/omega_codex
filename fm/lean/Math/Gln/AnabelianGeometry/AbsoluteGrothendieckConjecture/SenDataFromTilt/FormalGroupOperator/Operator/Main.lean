import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.DefectVanishes

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

theorem senOperatorSeriesForm_of_leibniz (hD : seqToPowerSeriesIsometry) (hDD : seqToPowerSeriesDeriv) (hSd : logEulerDerivBounded)
    (hL : leibnizRuleCoord) : senOperatorSeriesForm := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 H U vb n Th hR hG hHo hHH0 hv0 hv1 hMat hDer
  obtain ⟨hc0, hc1⟩ := sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1
  have hDDn := hDD p hp3 Cb TD R H U vb n hv0 hv1
  generalize sharpRadiusElement p TD vb n = c at hc0 hc1 hDDn ⊢
  haveI : Nonempty (Fin R × ℕ) := ⟨(⟨0, hR⟩, 0)⟩
  have hdictionary := hD p R c hc0 hc1
  have hDA : isCoeffIsometryAt p R c := hdictionary.1
  have hOA : isCoeffSurjectiveAt p R c := hdictionary.2
  obtain ⟨Csd, hCsd0, hS⟩ := hSd p hp3 ‖c‖ hc0 hc1
  have hSA : logEulerDerivBoundedBy p hp3 ‖c‖ Csd := hS
  have hPhi0 : ∀ v, tendstoZeroCofinite p v → senOperatorDefect p hp3 c Th v = 0 := fun v hv =>
    senOperatorDefect_all hp3 hc0 hc1 hDA hOA hCsd0 hSA hL hMat hDer hDDn v hv
  have hEq : ∀ v, tendstoZeroCofinite p v → seqToPowerSeries p c (infiniteMatrixMulVec p Th v) =
      logEulerDerivVec p hp3 (seqToPowerSeries p c v) + (columnSeriesMatrix p c Th).mulVec (seqToPowerSeries p c v) :=
    fun v hv => sub_eq_zero.1 (hPhi0 v hv)
  refine ⟨op_T_mem hDA hMat, op_T_le hDA hMat, fun v hv => hEq v hv, ?_, ?_⟩
  · intro f g hfg
    obtain ⟨v, hv, rfl⟩ := hOA f hfg.1
    obtain ⟨w, hw, rfl⟩ := hOA g hfg.2.1
    have hd := (hDDn v w hv hw).1 hfg
    have hwe : w = infiniteMatrixMulVec p Th v := hDer.1 v w hv hd
    rw [hwe, hEq v hv]
    rfl
  · intro f hf ε hε
    obtain ⟨v, hv, rfl⟩ := hOA f hf
    obtain ⟨k, a, u, hu, hsm⟩ := hDer.2 v hv ε hε
    refine ⟨k, a, fun l => seqToPowerSeries p c (u l), fun l => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (hu l).2
      exact ⟨seqToPowerSeries p c w, (hDDn (u l) w (hu l).1 hw.1).2 hw⟩
    · have hz : tendstoZeroCofinite p (v - ∑ l, a l • u l) :=
        op_c0_sub hv (op_c0_sum _ fun l _ => op_c0_smul _ (hu l).1)
      have he : (fun i => seqToPowerSeries p c v i - ∑ l, MvPowerSeries.C (a l) * seqToPowerSeries p c (u l) i) =
          seqToPowerSeries p c (v - ∑ l, a l • u l) := by
        rw [seqToPowerSeries_map_sub, seqToPowerSeries_sum]
        funext i
        simp only [Pi.sub_apply, Finset.sum_apply, seqToPowerSeries_smul_apply]
      rw [he, (hDA _ hz).2]
      exact hsm

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
