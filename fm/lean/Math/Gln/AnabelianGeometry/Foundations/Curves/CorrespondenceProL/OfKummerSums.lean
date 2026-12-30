import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.Powers
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerValues

noncomputable section

namespace PadicSections
namespace G

theorem of_detReal (hD : DetectingPolynomialExists) (hR : InducedCharactersAsKummerSums) : FrobeniusCorrespondenceProLClause :=
  partnerCharacters_of_parts (partnerOfProLHasLPowerOrder_of partnerPositivePowStable_holds hD) hR kummerExponentExists_holds kummerRootsExist_holds₂ kummerValuesInConstantUnits_holds

end G
end PadicSections

end
