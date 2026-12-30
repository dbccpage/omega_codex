import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.PrimeAvoidingSet
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.FreeCase
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.TranscendenceDegree
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.TwoBlocks

namespace PadicSections
namespace G

theorem e1Claim_holds : E1Claim := e1Claim_of primeAvoidingNonzeroPolynomials_holds e1Free_holds e1Trdeg_holds

theorem eliminationTwoVariableBlocks_holds : EliminationTwoVariableBlocks := e1SumOf_holds e1Claim_holds

end G
end PadicSections
