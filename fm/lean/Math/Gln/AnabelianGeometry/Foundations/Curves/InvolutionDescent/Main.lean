import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.FromDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DivisibilityMain

namespace PadicSections.G.Mv

theorem nIc_of (hPu : PuP) (hL : TowerLevelProperty) (hP0a : TowerPairFirstStep) (hP0c : TowerPairThirdStep) (hHw : FunctionFieldRiemannHurwitz) : NIc :=
  InvolutionExclusionProof.nIc_of_b hPu hL hP0a hP0c hHw nIb_of

end PadicSections.G.Mv
