import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.FromKummer
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTransfer.KummerFromApproximation

namespace PadicSections
namespace G

theorem proRWitnessOverFields_of_ap (h : FixedFieldApproximation) : ProRWitnessOverFields := proRWitnessOverFields_of_kummerChar (kummerCharOnCyclotomicSubgroup_of_approximation h)

end G
end PadicSections
