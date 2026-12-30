import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Unconditional
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TorsionKummerForms

namespace PadicSections
namespace G

theorem F0_leaves : F0Leaves where
  redPlace := K.reductionOfPlaces_holds
  redUnitPrin := ⟨K.reductionOfUnits_holds, K.reductionKeepsPrincipal_holds⟩
  liftL := fun _ => K.riemannRochSpaceReduction_holds
  disc := fun _ _ => K.residueDiscExpansion_holds
  torsInj := fun _ _ _ _ => Z.reductionTorsionInjective_holds
  kummer := fun _ _ _ => Z.kummerCoverReduction_holds

theorem F0_holds : BaseLevelStatement := F0_main F0_leaves

end G
end PadicSections
