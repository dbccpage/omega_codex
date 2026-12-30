import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.Subgroup

noncomputable section

namespace PadicSections
namespace G

theorem cLStarB1_holds : PadicSections.G.LevelCorrespondenceInProduct := by
  intro p l _ K _ D e1 t m b g x hgx
  exact rc2Sub_holds p l K D e1 t m b (g, x) hgx

end G
end PadicSections

end
