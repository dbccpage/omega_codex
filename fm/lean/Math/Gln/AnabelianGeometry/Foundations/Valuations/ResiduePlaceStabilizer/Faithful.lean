import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.FaithfulAssembly
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.ResidueCurve
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part06

noncomputable section

namespace PadicSections
namespace G

theorem residueAction_faithful : ResidueActionFaithful :=
  residueAction_faithful_of_isFunField (residueCurve_isFunField_of_stable grdOne2StabF_holds)

end G
end PadicSections
