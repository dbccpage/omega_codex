import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
theorem specialisation_of_sp1_of_levelGenus : FixedGaussPointExists → StableValuationDirectionStatement → ReducesToFullTower := by
  intro sp rt p _ Y k _ _ _ T hF k₀ _ _ _ O π x hπ hx 𝒯 B hT hE hfr
  obtain ⟨j, R, hR, hu, hL⟩ := sp p Y k T hF k₀ O π x hπ hx 𝒯 B hT hE hfr
  refine ⟨j, R, hR, hu, rt p Y k T hF k₀ O π _ hπ ?_ R hR ((hu R hR).2 rfl) (fun W d hW hd => hfr j R W d hR hW hd) hL⟩
  exact div_mem (sub_mem hx (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
end ProPGrothendieck.CurveFamilyReduction
