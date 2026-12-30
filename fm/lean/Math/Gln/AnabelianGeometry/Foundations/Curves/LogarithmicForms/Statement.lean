import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

namespace PadicSections
namespace G

def HBlockFromN : Prop :=
  (∀ (p : ℕ) (ka E : Type) [Field ka] [Field E] [Algebra ka E], GaloisInertiaProperties p ka E (HE.Cl E)) →
    BlockH

end G
end PadicSections
