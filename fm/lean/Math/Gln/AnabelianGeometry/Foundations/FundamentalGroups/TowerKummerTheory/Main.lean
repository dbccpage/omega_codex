import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

theorem towerPlacesLieOverLayer_holds : TowerPlacesLieOverLayer := by
  intro k L A _ _ _ _ _ l S hT H _
  exact ⟨towerPlace_restricts_to_layer hT.2.2.2.2.1 H, layerPlace_extends_to_tower H⟩

theorem kummerPicTorsionCount_of_towerKummerTheory (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hFun : LayerIsFunctionField) : KummerPicTorsionCount :=
  kummerPicTorsionCount_of_places hK hC (PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed) hFun towerPlacesLieOverLayer_holds

end G
end PadicSections

end
