import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerIsomorphism.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerHasNonConstant_holds : LayerHasNonConstant := by
  intro k L A _ _ _ _ _ l hF H
  obtain ⟨x, hx, -⟩ := hF.2.1
  refine ⟨algebraMap L (maximalProLExtension k L A l) x, IntermediateField.algebraMap_mem _ x, fun c hc => ?_⟩
  have e : x = algebraMap k L c := (algebraMap L (maximalProLExtension k L A l)).injective hc
  exact hx (e ▸ isAlgebraic_algebraMap c)

end G
end PadicSections

end
