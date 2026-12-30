import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.FiniteClasses
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.NormPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02

namespace PadicSections
namespace G

theorem SaVNormC_holds : NormClassFiniteness := SaVNormA_of sa_vPullAdd normOfPrincipalPullback_holds

end G
end PadicSections
