import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.IndependenceOfRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.RootsOfUnitySurjective

namespace PadicSections
namespace G

theorem rc2Indep_holds : PadicSections.G.Rc2Indep :=
  rootSum_independent_of_choices_of cLStarA1_holds

end G
end PadicSections
