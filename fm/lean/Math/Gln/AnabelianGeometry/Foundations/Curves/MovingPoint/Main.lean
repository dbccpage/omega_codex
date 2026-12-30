import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Main02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.AvoidingFiniteSetsStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PointwiseAndGeneric
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PullbackRelation
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Degrees
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.FiniteTranslates
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.NormPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Norm
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.FiniteClasses
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.AvoidingFiniteSets
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SplittingOffFiniteSet
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PullbackRelation
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.FiniteTranslates
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.MovingLemmaForDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Pointwise

namespace PadicSections
namespace G

theorem sa_vTop_of (hG : MovingPointGenericAvoiding) (hA : MovingPointAbsorption) (hV : PullbackSumPrincipal) (hD : JetDeterminantFiniteness) :
    SaVBlockOut :=
  sa_vBlock_of_leaves (movingPointExists_of_pointwiseAvoiding movingPointPointwiseAvoiding_holds hG hA) SaVGlueRel SaVGlueFin sa_vBelowMap sa_vPullEx
    sa_vPullUniq sa_vPullAdd divisorPullbackPrincipal_holds₂ normOfPrincipalPullback_holds hV SaVMoveA_holds hD SaVNormC_holds

end G
end PadicSections
