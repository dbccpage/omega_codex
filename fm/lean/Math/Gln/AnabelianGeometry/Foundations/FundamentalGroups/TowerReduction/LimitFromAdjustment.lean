import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Adjustment
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseDatum

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem towerReductionOfBase_of_preReduction (hP : TowerPreReductionExists) : TowerReductionOfBase := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hG R hR io hio
  obtain ⟨P⟩ := hP k L A F AA l hb hAA halg hl hl0 S z hS hz O hO hc G hG R hR
  exact nonempty_towerReduction_of_adjustment hb.2.2.1 hb.2.2.2.1 halg hO P io hio

theorem towerReduction_of_preReduction (hC : ConstantCurveGaussReduction) (hSO : RankOneOverPlace) (hRP : Api_RedPlace5G.{0})
    (hRPr : ReductionKeepsPrincipal.{0}) (hPt : ConstantGenericPlacesUnique) (hP : TowerPreReductionExists) : TowerReductionExists :=
  towerReduction_of_base_and_tower (base_reduction_datum hC hSO hRP hRPr hPt) (towerReductionOfBase_of_preReduction hP)

end G
end PadicSections
