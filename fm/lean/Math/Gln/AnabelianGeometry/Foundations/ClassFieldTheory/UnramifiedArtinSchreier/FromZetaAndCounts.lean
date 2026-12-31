import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.GeometricFieldData
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.ClassGroup

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem unramifiedArtinSchreier_of_stableRankEqUnitRootCount (hTL3 : AbelianisedLayerKummer.SingleFunctionFieldTorsion) (hZt : StableRankEqUnitRootCount) : AbstractArtinSchreierFiniteTorsion := artinSchreierClasses_of_unitRoots_of_section hTL3 hZt p1V_holds

theorem p1_holds_of (hTL3 : AbelianisedLayerKummer.SingleFunctionFieldTorsion) (hZt : StableRankEqUnitRootCount) (hW : HR.WeilSchmidtFrobenius) (hS : ConstantExtensionFrobeniusData) : ArtinSchreierClassesFiniteTorsion :=
  cFP1L2_of hTL3 hZt p1V_holds hW hS

end FunctionFieldLFunctionRoots
end G
end PadicSections
