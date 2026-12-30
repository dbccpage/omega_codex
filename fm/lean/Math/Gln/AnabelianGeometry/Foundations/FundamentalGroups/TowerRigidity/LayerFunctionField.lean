import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerReduction
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

namespace PadicSections.G

theorem genRigFun : FiniteLayerIsFunctionField := by
  intro k L A _ _ _ _ _ hk hL N hN
  letI := GenRigAlg k L A N
  haveI : IsScalarTower k L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsAlgClosed k := hk
  exact isFunField_of_finiteDimensional₅ (k := k) (F := L) (F₁ := N) hL

end PadicSections.G
