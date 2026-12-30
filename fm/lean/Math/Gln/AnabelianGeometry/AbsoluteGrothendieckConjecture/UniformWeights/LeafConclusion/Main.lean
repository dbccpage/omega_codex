import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.LeafConclusion.NonnegativeWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.AugmentationIdeal

namespace AbsoluteGrothendieck.UniformWeights.LeafWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem maximalLeafDimOfNegativeWeight_holds : MaximalLeafDimOfNegativeWeight p := maximalLeafConclusion_holds p

theorem no_negative_weight_of_no_negative_member : LE_Cut p := nonnegativeWeightsConclusion_holds p

theorem localStepAtPlace_of_eigenbases : UniformWeightSurfaceGroups.SymAuxiliaryStatement p → LiftMaximalLeafCycleJetsSemisimple p → EigenbasesOnLinesAndPlanes p → ExistsSemisimpleCorrection p → LocalStepStatement p := by
  intro hS hA hC hB X hJ hn M
  obtain ⟨m, b, w, hm, hM⟩ := maximalLeafDimOfNegativeWeight_holds p hS X M hn
  obtain ⟨h1, h2⟩ := hC hB M.toDat m b w (TM.OpenSubgroupModule.LocalDataAssembly₂.as_fib (by apply TM.OpenSubgroupModule.Rel.relation_module_properties_hold) M) hM hm (hA X M m b w hJ hM)
  refine ⟨h1, fun c hc => ?_⟩
  have h3 := h2 c hc
  rwa [((TM.OpenSubgroupModule.Abelianisation.ab_main X M.V M.V_open).2 M.h M.act M.ab M.pair M.full).2.2 M.N
    (TM.OpenSubgroupModule.LocalDataAssembly₂.as_lat M.toDat) c hc] at h3

theorem theoremUnderCondition_cycleJets : UniformWeightSurfaceGroups.SymAuxiliaryStatement p → LocalStepStatement p → TM.AuxiliaryGroupStatement p → TheoremUnderCondition p (c1 p) := by
  intro _ hL hT H0 F _ _ _ _ _ _ ρ g a b s hH hJ
  obtain ⟨hG, hS, hH2, hU⟩ := hH
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, e, hl⟩ :=
    InertiaProjectiveLifting.special_lift_exists p H0 F ρ g a b hG.2.1 hG.2.2.1 hS hG.2.2.2.2.1 hH2
  let X : TM.SurfaceGroupLiftData p := ⟨H0, F, ρ, hG, Ph, g, gen, pr, ρt, e, hl, s, hU⟩
  by_cases hn : ∃ k : ℤ, k < 0 ∧ s k ≠ 0
  · exact hT X (hL X hJ hn)
  · exact no_negative_weight_of_no_negative_member p X fun k hk => by
      by_contra h
      exact hn ⟨k, hk, h⟩

end AbsoluteGrothendieck.UniformWeights.LeafWeights
