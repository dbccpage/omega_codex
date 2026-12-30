import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FromTraceFormula
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Main

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem twistedLRational_of_equivariant_setup_count_dual (ha : EquivariantTraceFormula) (hb : ExistsTowerSetup) (hc : FixedPlaceTraceCount) (hd : DualInvariantsVanish) : LratX :=
  twistedLRational_of_traceFormula CurveTraceFormulaUnconditional.curveTraceFormula_holds ha hb hc hd

end FunctionFieldLFunctionRoots
end G
end PadicSections
