import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.WeightFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.LinkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.Eigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.Span
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.ActionModuloSaturation

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Matrix Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.Top
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem good_of_jetsHodgeTate {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hPro : ProP p F) (hAct : isJointlyContinuousAction p H0 F ρ) (N0 : Subgroup F) (hNn : N0.Normal)
    (hT : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.JetsHodgeTate p ρ N0) : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Good p ρ N0 := by
  classical
  have hM := AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.coordinatesExist_holds₃ p
  have hF := AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.foxDerivationExists_holds p
  have hS := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.magnusImagesSpan_holds p
  have hB := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.conjugationStableSpace_holds₂ p
  have hE := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.weightVectorsOfFunctionals_holds p
  intro V W hV hNV R m b q hb h act ab hP hab0 hK
  obtain ⟨D, U, hD, hU⟩ := hF H0 F ρ hPro hAct V W hV R m b q hb h act ab hP hK
  refine ⟨D, U, hD, ⟨act.G_open, le_rfl⟩, hU.1, hU.2.1, hU.2.2, fun n' z hz k => ?_⟩
  obtain ⟨m', π, hπ⟩ := AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂.lat_main p h n' (k + 1)
  obtain ⟨hadd, hsm, hker, hspan⟩ := AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesJets.jet_main p h (R + m) n' k z hz
  choose s hs using fun a : Fin m' => hπ.1 (Pi.single a (1 : ℤ_[p]))
  have hje := AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.end_jet_eq p z π hπ s hs le_rfl hadd hsm hker
  obtain ⟨H, hHo, hHG, hws⟩ := functionals_spanned_by_weight_vectors p ρ _ hNn hT V W hV hNV b q hb act ab hP hab0 hK
    D U hD n' (k + 1) m' π hπ
  obtain ⟨Hz, hzo, hzG, hz2⟩ := (hM H0 F ρ hAct V h act ab hP).2.2 n'
  have hac : ∀ σ ∈ H, ∀ y : W, D (acW p ρ W σ y : F) = auxiliaryActionDatum p act U σ (D (y : F)) := by
    intro σ hσ y
    have h0 : σ ∈ H0 := hP.1 (hHG hσ)
    have h1 : ρ ⟨σ, h0⟩ (y : F) ∈ W := (hK ⟨σ, h0⟩ (hHG hσ) y).2 y.2
    rw [acW, dif_pos ⟨h0, h1⟩]
    exact hD.2.2.2.2 ⟨σ, h0⟩ (hHG hσ) y y.2
  obtain ⟨N, M, c, y, w, hw, heig, hsp⟩ := hE W (Fin (R + m) × Fin m') (acW p ρ W) H (JetWeightSet (k + 1))
    (fun y : W => complexPadicCoordinates p π (D (y : F))) (hS H0 F ρ V W R m b q hb h act ab hP D U hD n' (k + 1) m' π hπ)
    hws (fun σ hσ l => by
      obtain ⟨B, hBB⟩ := hB h (R + m) n' (k + 1) m' act U π hπ σ
      refine ⟨fun i' => ∑ i, (σ⁻¹ • l i) * padicIntToComplexPadic p (B i i'), fun y => ?_⟩
      rw [hac σ hσ]
      simp only [complexPadicCoordinates, hBB, Matrix.mulVec, dotProduct, Finset.sum_mul, inertia_smul_sum₂, inertia_smul_mul₄, inertia_smul_padicIntToComplexPadic₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ∀ u : Fin (R + m) × Fin m' → ℤ_[p], padicIntToComplexPadic p (∑ j, u j) = ∑ j, padicIntToComplexPadic p (u j) from
        fun u => map_sum (rankOneBaseCp p).ι u _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ∀ u v : ℤ_[p], padicIntToComplexPadic p (u * v) = padicIntToComplexPadic p u * padicIntToComplexPadic p v from
        fun u v => map_mul (rankOneBaseCp p).ι u v, mul_assoc])
  have hL : ∀ x : Fin (R + m) → padicIntMvPowerSeries p h,
      padicSeriesVecJet p k z x = AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.coordinateJetLinearMap p k z s (complexPadicCoordinates p π x) := hje
  refine ⟨H ⊓ Hz, hHo.inter hzo, inf_le_left.trans hHG, fun σ hσ => hz2 σ hσ.2, N, M, c,
    fun l q' => D (y l q' : F), fun l => (w l).toNat, fun hk l => ?_, fun σ hσ l => ?_, fun v hv => ?_⟩
  · have := (hw l).2 (by omega)
    show (w l).toNat ≤ 1
    omega
  · have e := congrArg (AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.coordinateJetLinearMap p k z s) (heig σ hσ.1 l)
    simp only [map_sum, map_smul, ← hL, hac σ hσ.1] at e
    rw [← cyclotomicCharPow_eq_pow_toNat p σ _ (hw l).1]
    exact e
  · refine Submodule.span_le.mpr ?_ (hspan v hv)
    rintro _ ⟨x', rfl⟩
    show padicSeriesVecJet p k z x' ∈ _
    rw [hL]
    have hx : complexPadicCoordinates p π x' ∈ Submodule.span ℂ_[p]
        (Set.range fun l => ∑ q', c l q' • complexPadicCoordinates p π (D (y l q' : F))) := by
      rw [hsp]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂.coordinateJetLinearMap p k z s) hx
    rw [Submodule.map_span, ← Set.range_comp] at h2
    simpa only [Function.comp_def, map_sum, map_smul, ← hL, SetLike.mem_coe] using h2

theorem goodOfJetsHodgeTate_holds : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.GoodOfJetsHodgeTate p := fun _ c hT =>
  good_of_jetsHodgeTate p c.ρ c.hyp.1.2.2.1 c.hyp.1.2.2.2.2.1 _ (Subgroup.is_normal_topologicalClosure _) hT
end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
