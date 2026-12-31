import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrbits

namespace ProPGrothendieck.VirtuallySolubleAction
theorem mm_of_if_im_cf : IR.IrreducibleLayersCriterion → IR.IrreducibleLayersExample → CurvesHaveNoFiniteOrbit → MM := by
  intro hF hM hC p _ r d h1 h2 h3 H
  have sp : IsSubPadic p ℚ_[p] := ⟨ℚ_[p], _, inferInstance, IntermediateField.fg_of_noetherian ⊤, ⟨.id _⟩⟩
  refine hM p r d h1 h2 h3 ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3 e1 e2 s
  obtain ⟨c, i⟩ := (hF p ℚ_[p] h1 sp Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3).1 s
  obtain ⟨f, t⟩ := hC p ℚ_[p] h1 sp Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3 i c
  exact H Ω Q E F A R j π a1 a2 a3 a4 a5 a6 a7 a8 g a b b1 b2 b3 e1 e2 i f t
end ProPGrothendieck.VirtuallySolubleAction
