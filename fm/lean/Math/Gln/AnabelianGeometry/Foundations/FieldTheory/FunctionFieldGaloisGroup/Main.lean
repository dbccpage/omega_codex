import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.FromFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PowersOnTorsion

namespace PadicSections
namespace G

theorem powerRelationKilledByUnramified_holds : PowerRelationKilledByUnramified := powerRelationKilledByUnramified_of_powerAgrees powerAgreesWithFrobeniusOnTorsion_holds

theorem galoisInertiaProperties_holds (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] : GaloisInertiaProperties p ka E A :=
  galoisInertiaProperties_of_powerAgrees powerAgreesWithFrobeniusOnTorsion_holds p ka E A

end G
end PadicSections
