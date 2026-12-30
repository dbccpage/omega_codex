import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

theorem funFieldHasGenus_holds : FunFieldHasGenus := by
  intro k F _ _ _ hk hF
  exact (PadicSections.V.CBaseT_base k F hF).1

end G
end PadicSections

end
