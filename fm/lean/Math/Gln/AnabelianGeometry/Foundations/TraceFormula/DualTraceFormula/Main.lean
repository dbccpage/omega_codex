import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Reduction
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.OrbitAdmissible
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.TrivialZeta
import Gln.AnabelianGeometry.Foundations.LFunctions.InvariantDivisorZeta.OrbitFactor
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitDeterminant.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Main

namespace PadicSections
namespace G

theorem detEqZeta_holds : DualTraceFormula :=
  detEqZeta_of_parts addOrbitAdmissible_holds zeta_addOrbit_holds zetaTrivial_holds detAddOrbit_holds
    detTrivial_holds

end G
end PadicSections
