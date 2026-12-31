import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionGenusBound.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.PicardCounts

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2D2Fun_holds : FiniteExtensionIsFunctionField := by
  intro k₁ L A _ hk _ _ _ _ hL N hN
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact UltralimitFunctionField.isFunField_of_finiteDimensional₄ hk hL

end G
end PadicSections
