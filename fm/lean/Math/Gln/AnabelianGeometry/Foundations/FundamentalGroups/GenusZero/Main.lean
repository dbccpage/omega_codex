import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.FromFrobeniusDensity
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Main

namespace PadicSections
namespace G

theorem genusZeroEach_holds : Nf0Each := nf0Each_of_denFrob density_frobenius_form_holds

theorem genusZeroCore_holds : Nf0Core := nf0Core_of_denFrob density_frobenius_form_holds

end G
end PadicSections
