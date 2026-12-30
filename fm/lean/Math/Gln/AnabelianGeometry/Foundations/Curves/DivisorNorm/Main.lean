import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02

namespace PadicSections
namespace G

theorem VNormC_holds : ClassFinitenessOfPullback := VNormA_of vPullAdd normOfPrincipalPullback_holds₂

end G
end PadicSections
