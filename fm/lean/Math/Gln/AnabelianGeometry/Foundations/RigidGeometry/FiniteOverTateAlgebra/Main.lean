import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Denominator
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem finiteOverTateAlgebra_holds (hM1 : M1) (hM2 : M2) (hL1 : L1) : FiniteOverTateAlgebra :=
  finiteOverTateAlgebra_of_parts hM1 hM2 hL1 (integralAfterDenominator_of hM1) (independentOverTateAlgebra_of hM1)
end PadicSections.G.LocalCurveModels
