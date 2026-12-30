import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem fibre_at_each_place_of_weight_criterion : SystemsCocyclesSecondHomology → DecompositionLocalConj → FibreOfWeightsZeroOne → WeightSpaceDimension → CornerKernelWeightZero → SenOperatorWeightCriterion → FibreAtEachPlace := by
  intro sy lo fi dw fl se p _ Y Z W V hV we h2 X t ht
  have l := (lo p Y Z W V hV).1
  refine ⟨(fi p Y Z _ l we h2 X t ht).imp fun _ h => h.1, fun S hS _ O h x hx => ?_⟩
  obtain ⟨f1, f2⟩ := fl p Y Z _ l O h x S hx we h2 hS.2.1
  refine ⟨f1, f2, fun U T ρ Θ ro sn => ?_⟩
  obtain ⟨s1, s2⟩ := (se p Y Z W O h x U T ρ hx ro V hV).2 (we ⟨O, hx.1⟩) Θ sn
  refine ⟨s1, fun α => ?_⟩
  obtain ⟨-, y2, y3, -⟩ := (sy p Y O).2 h x hx
  obtain ⟨ψ, c, z, e1, rfl⟩ := (y2 1 0 (by simp) α).1 (by simp [SeriesGrowthTranscendence.sy])
  have z0 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  have e2 := (y3 ψ c 1 0 z z0 e1).1
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c := ⟨continuousOn_const, z.2.1, rfl, fun a ha b hb => ⟨by simp, by rw [(z.2.2.2 a ha b hb).2, e2 ha]⟩⟩
  rw [f1 0 1 (fun _ => by simp), (dw p Y Z _ l O h x hx we h2).2.2 c z1, s2 c z1]
  rfl
end ProPGrothendieck.SurfaceActionWeightCriterion
