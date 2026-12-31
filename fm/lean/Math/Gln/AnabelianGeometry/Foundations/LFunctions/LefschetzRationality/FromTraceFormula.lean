import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.IdempotentAndUnit
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.IntegralEigenvalues
import Gln.AnabelianGeometry.Foundations.Parts.LratGlue

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem of_X1 (h1 : AveragedTwistedLefschetz) : LratX :=
  lefschetzRationality_of_averagedTwistedLefschetz h1 characterIdempotentNormalized_holds cardDivCharacterIsUnit_holds idempotentTracePowerSum_holds

theorem twistedLRational_of_traceFormula (hR : CurveTraceFormula.Stmt) (ha : EquivariantTraceFormula) (hb : ExistsTowerSetup) (hc : FixedPlaceTraceCount)
    (hd : DualInvariantsVanish) : LratX :=
  of_X1 (parts_lemma106 hR ha hb hc hd)

end FunctionFieldLFunctionRoots
end G
end PadicSections
