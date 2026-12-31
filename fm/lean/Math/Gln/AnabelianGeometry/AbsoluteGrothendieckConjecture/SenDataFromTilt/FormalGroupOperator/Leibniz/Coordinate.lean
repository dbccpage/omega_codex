import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.PointwiseEstimate

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter Topology

noncomputable section

theorem lb_fix1 {p : ℕ} [Fact p.Prime] (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    (1 + X 0 - 1 : MvPowerSeries (Fin 1) ℂ_[p]) * f = X 0 * f := by
  rw [add_sub_cancel_left]

theorem leibnizRuleCoord_holds : leibnizRuleCoord := by
  intro p _ hp3 r H R U v w hr0 hr1 hD
  obtain ⟨hv, hw, Hv, hHo, hHle, hfix, hT⟩ := hD
  have hX : (X 0 : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := lb_X_mem r
  have hS : (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    (logEulerDeriv_mem_and_gaussNorm_le hr0 hr1 (X 0) hX).1
  have hv' : ∀ i, (v i : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hv
  have hw' : ∀ i, (w i : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hw
  refine ⟨fun i => Subring.mul_mem _ hX (hv' i),
    fun i => Subring.add_mem _ (Subring.mul_mem _ hS (hv' i)) (Subring.mul_mem _ hX (hw' i)),
    Hv, hHo, hHle, ?_, ?_⟩
  · intro σ hσ hχ
    rw [act_multFormalGroupCoord_mul, hfix σ hσ hχ, lb_act_X, hχ, binomialSeries_one_eq_one_add_X]
    funext i
    exact lb_fix1 (v i)
  · set F := 𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] (1 : padicInertiaSubgroup p) with hF
    have hχ1 : Tendsto (fun σ => inertiaCyclotomicCharVal p σ) F (𝓝 1) := by
      have := (inertiaCyclotomicChar_cont (p := p)).tendsto 1
      simp only [map_one, Units.val_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hχ : Tendsto (fun σ => inertiaCyclotomicCharVal p σ) F (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hχ1, eventually_nhdsWithin_of_forall fun σ hσ => hσ.2⟩
    have hβ := (lb_binQ1 (p := p) hr0 hr1).comp hχ
    have hδ : Tendsto (fun σ => ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1)‖) F (𝓝 0) := by
      simp only [AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
      have := (hχ1.sub_const 1).norm
      rw [sub_self, norm_zero] at this
      exact this
    have hρ : ∀ σ i, (senSemilinearAction p hp3 U σ v i : MvPowerSeries (Fin 1) ℂ_[p]) ∈
        tateAlgebraEqualRadius ℂ_[p] 1 r := fun σ i =>
      (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_mulVec_le₂ r hr0.le (senCocycleMatrixCp p U σ) 1 zero_le_one
        (fun i j => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0.le hr1).1)
        (fun i j => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.map_padicIntSeries_mem_and_gaussNorm_le_one (U σ i j) r hr0.le hr1).2)
        (fun i => (multFormalGroupFunctions p hp3).act σ (v i))
        (fun i => (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le (multFormalGroupFunctions p hp3) σ hr0 hr1 (hv i)).1)).1 i
    have hA : ∀ σ, (padicBinomialSeries₂ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 : MvPowerSeries (Fin 1) ℂ_[p]) ∈
        tateAlgebraEqualRadius ℂ_[p] 1 r := fun σ => by
      have := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le (multFormalGroupFunctions p hp3) σ hr0 hr1 hX).1
      rw [← lb_act_X]
      exact this
    set V := vectorGaussNorm r v with hV
    set W := vectorGaussNorm r w with hW
    have hVn : 0 ≤ V := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r v
    have hWn : 0 ≤ W := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r w
    have hB := ((hβ.mul (tendsto_const_nhds (x := V) |>.add
      (hδ.mul (hT.add (tendsto_const_nhds (x := W)))))).add
      ((tendsto_const_nhds (x := polyradiusGaussNorm (fun _ : Fin 1 => r)
        ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0)))).mul
        (hδ.mul (hT.add (tendsto_const_nhds (x := W)))))).add
      ((tendsto_const_nhds (x := r)).mul hT)
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hB
    refine squeeze_zero' (Eventually.of_forall fun σ => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r _) ?_ hB
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hc : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) ≠ 0 := by
      intro h
      apply hσ.2
      exact sub_eq_zero.mp (AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.rankOneBaseCp_iota_injective p (h.trans (map_zero _).symm))
    have hE0 := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_nonneg r (fun i => C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (senSemilinearAction p hp3 U σ v i - v i) - w i)
    have hβ0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r)
      (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        (padicBinomialSeries₂ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) -
        (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0))
    have hS0 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg (fun _ : Fin 1 => r)
      ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0))
    have hle : ∀ (u : Fin R → (rankOneBaseCp p).PS) (i : Fin R),
        polyradiusGaussNorm (fun _ : Fin 1 => r) (u i) ≤ vectorGaussNorm r u :=
      fun u i => AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r u i
    refine AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.vectorGaussNorm_le_of_forall_le r _ (by positivity) _ fun i => ?_
    have hEi := hle (fun i => MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      (senSemilinearAction p hp3 U σ v i - v i) - w i) i
    rw [act_multFormalGroupCoord_mul, lb_act_X]
    exact lb_core hr0 _ hc _ _ (v i) (w i) _ (hA σ) hS (hv' i) (hw' i) (hρ σ i) _ W V
      hEi (hle w i) (hle v i)

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
