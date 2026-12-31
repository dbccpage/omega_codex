import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Reduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.Part06
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem logDerivative_of_formalLogarithmConverges (hL : FormalLogarithmConverges) (h1 : L1) (h3 : L3) (n3 : N3) (r1 : R1) : O2 := logDerivative_of_restriction_of_convergence discRestrictionCommutes_holds hL h1 h3 n3 r1
end PadicSections.G.LocalCurveModels
