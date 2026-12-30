import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Main

namespace PadicSections
namespace G

theorem functionFieldGaloisInertia_holds : FunctionFieldGaloisInertia := by
  intro p ka E _ _ _
  exact galoisInertiaProperties_holds p ka E (HE.Cl E)

end G
end PadicSections
