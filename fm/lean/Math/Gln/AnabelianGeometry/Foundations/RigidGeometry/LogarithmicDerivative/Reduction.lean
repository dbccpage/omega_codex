import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part04
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem logDerivative_of_restriction_of_convergence (hR : DiscRestrictionCommutes) (hL : FormalLogarithmConverges) (h1 : L1) (h3 : L3) (n3 : N3) (r1 : R1) : O2 :=
  logDerivative_of_clauses logDerivativeFirstClause_holds (logDerivativeSecondClause_of_coeffsMem chordFunctionCoeffsMem_holds) (logDerivativeThirdClause_of_coeffsMem chordFunctionCoeffsMem_holds) (logDerivativeFourthClause_of_steps chordLogDerivativeCoeffs_holds hR hL) h1 h3 n3 r1
end PadicSections.G.LocalCurveModels
