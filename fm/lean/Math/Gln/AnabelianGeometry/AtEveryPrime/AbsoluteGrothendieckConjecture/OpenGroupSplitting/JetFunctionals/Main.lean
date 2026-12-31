import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements


namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology AbsoluteGrothendieck.SenOperatorOnFunctions

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem jetFunctionalsSpannedByWeights_holds_atEveryPrime : JetFunctionalsSpannedByWeightsAtEveryPrime p := by
  intro hNat H0 F _ _ _ _ _ _ ρ g n α β x hM hW c hc V W hVo R m b q hB h act ab hP hK D U hF n' j m' π hπ
  classical
  have hVW : V ≤ W := hB.1
  have hWo : IsOpen (W : Set F) := Subgroup.isOpen_mono hVW hVo
  have hab := hP.2.2.1
  have hV'o : IsOpen (powDivisibleSubgroup p V ab hab n' : Set F) := isOpen_divisibilitySubgroup p hVo ab hab n'
  have hG := AbsoluteGrothendieck.SenOperatorOnFunctions.Top.hodgeTateJetsOfOpenSubgroup_holds_atEveryPrime p H0 F ρ g n α β x hM hW c hc _ hV'o 1 (isPPowerOrderChar_one₂ p _)
  obtain ⟨H, hHo, hH0, hsp⟩ := hG.1 j
  refine ⟨H ⊓ act.G, hHo.inter act.G_open, inf_le_right, fun l => ?_⟩
  have hs := hsp _ (isJet_coordinateJetFunctional p hVW hVo hWo ab hab D hF.1 hF.2.2.2.1 π hπ l)
  let r : (F → ℂ_[p]) →ₗ[ℂ_[p]] (W → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : W → F)
  have e : (fun y : W => ∑ i, l i * complexPadicCoordinates p π (D (y : F)) i) =
      r (fun y => coordinateJetFunctional p π l (extendCrossedMap W V D y)) := by
    funext y
    simp [r, LinearMap.funLeft_apply, coordinateJetFunctional, extendCrossedMap]
  rw [e]
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span r hs)
  rintro _ ⟨f', ⟨hf'J, k, hk⟩, rfl⟩
  by_cases h0 : f' = 0
  · rw [h0, map_zero]; exact Submodule.zero_mem _
  unfold WeightFunctionSpan
  refine Submodule.subset_span ⟨k, ⟨hNat H0 F ρ g n α β x hM hW c hc _ hV'o j H k f' hHo hH0 h0 hf'J hk,
    fun hj => ?_⟩, ?_⟩
  · subst hj
    rcases hG.2 H k f' hHo hH0 h0 hf'J hk with rfl | rfl <;> norm_num
  · intro σ hσ y
    have hσ0 : σ ∈ H0 := hP.1 hσ.2
    have hy : ρ ⟨σ, hσ0⟩ (y : F) ∈ W := (hK ⟨σ, hσ0⟩ hσ.2 y).2 y.2
    have ea : acW p ρ W σ y = ⟨ρ ⟨σ, hσ0⟩ y, hy⟩ := by
      rw [acW, dif_pos ⟨hσ0, hy⟩]
    simp only [r, LinearMap.funLeft_apply, Function.comp_apply, ea]
    exact hk ⟨σ, hσ0⟩ hσ.1 y

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.JetFunctionals
