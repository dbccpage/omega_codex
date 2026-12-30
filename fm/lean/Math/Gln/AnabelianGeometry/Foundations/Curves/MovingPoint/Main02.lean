import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SplittingOffFiniteSet
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PullbackRelation02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.FiniteTranslates02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.MovingLemmaForDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.AdditiveUnique02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Pointwise

namespace PadicSections
namespace G

theorem vTop_of (hG : GenericDataOfPointwiseAvoidingFinite) (hA : ConstantPointAbsorption) (hV : PullbackSumPrincipal₂) (hD : JetDeterminantClassFiniteness) :
    VBlockOut :=
  vBlock_of_leaves (oneMovingPointExists_of_avoidingFinite pointwiseDataAvoidingFinite_holds hG hA) VGlueRel VGlueFin vBelowMap vPullEx
    vPullUniq vPullAdd divisorPullbackPrincipal_holds normOfPrincipalPullback_holds₂ hV VMoveA_holds hD VNormC_holds

end G
end PadicSections
