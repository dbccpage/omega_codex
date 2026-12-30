import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Descent
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Part01
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Part03
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Eigenvector
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerClass
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.IntersectionFunctionField

namespace PadicSections.G.Mv

namespace InvolutionExclusionProof

theorem nIc_of_b (hPu : PuP) (hL : TowerLevelProperty) (hP0a : TowerPairFirstStep) (hP0c : TowerPairThirdStep) (hHw : FunctionFieldRiemannHurwitz) (hB : NIb) : NIc :=
  InvolutionExclusionAssembly.glue
    (KummerDescentAssembly.nIa_of subfieldEigenvectorExists_of (eigenvectorKummerDivisor_of hL hP0a) (KummerDescentProof.kummerClassAntiInvariantDescent_of hL hP0c hPu infIsFunctionField_of)
      (SeparableDegreeBoundProof.separableDegreeSqBound_of (KummerDescentProof.kummerClassAntiInvariantDescent_of hL hP0c hPu infIsFunctionField_of) infIsFunctionField_of hP0a hHw) infIsFunctionField_of)
    hB hPu

end InvolutionExclusionProof

end PadicSections.G.Mv
