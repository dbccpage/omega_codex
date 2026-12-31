import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.MatricesNearOne
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FromFourSteps

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem dualInvariantsVanish_holds : DualInvariantsVanish := dualInvariantsVanish_of traceSqEqFourOfPowFixedRowVector_holds

theorem twistedLRational_of_equivariant_setup_count (ha : EquivariantTraceFormula) (hb : ExistsTowerSetup) (hc : FixedPlaceTraceCount) : LratX :=
  twistedLRational_of_equivariant_setup_count_dual ha hb hc dualInvariantsVanish_holds

end FunctionFieldLFunctionRoots
end G
end PadicSections
