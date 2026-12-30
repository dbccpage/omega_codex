import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromCharacters
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FixedClassBoundFromPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.Main

namespace PadicSections
namespace G

theorem powerRelationKilledByUnramified_of_powerAgrees (hP : PowerAgreesWithFrobeniusOnTorsion) : PowerRelationKilledByUnramified :=
  powerRelationKilledByUnramified_of_picardBound functionFieldOverClosureConstants_holds root_fixed_by_inertia_iff_dvd_divisor (twistedFixedPicardTorsionBound_of_power hP)

theorem galoisInertiaProperties_of_powerAgrees (hP : PowerAgreesWithFrobeniusOnTorsion) (p : ℕ) (ka E A : Type) [Field ka] [Field E]
    [Field A] [Algebra E A] [Algebra ka E] : GaloisInertiaProperties p ka E A :=
  galoisInertiaProperties_of_powerRelationKilled (powerRelationKilledByUnramified_of_powerAgrees hP) p ka E A

end G
end PadicSections
