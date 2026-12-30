import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.FrobeniusDegree

noncomputable section

namespace PadicSections
namespace G

theorem partnerExistsAtLevel_holds : PadicSections.G.PartnerExistsAtLevel :=
  PartnerExistsOfFrobenius.partnerExistsAtLevel_of FrobeniusMultipleDegreeExists.cFrobDeg_holds

end G
end PadicSections

end
