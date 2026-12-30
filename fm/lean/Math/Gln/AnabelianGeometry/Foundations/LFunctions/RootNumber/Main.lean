import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Reduction
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ClassFunctionLimit
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.LimitExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.PowerTraceBound

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem rootProductEqEpsilonSq_of_uniformRootExponentNearOne (hFin : FunctionFieldDivisorFiniteness) (hR : UniformRootExponentNearOne) : RootProductEqEpsilonSq :=
  rootProductEqEpsilonSq_of_traceLimits hR (classFunctionTraceLimitOfRoots_of hFin) (traceDifferenceLimitZero_holds hFin tracePrimePowerNearTwo_holds)

end FunctionFieldLFunctionRoots
end G
end PadicSections
