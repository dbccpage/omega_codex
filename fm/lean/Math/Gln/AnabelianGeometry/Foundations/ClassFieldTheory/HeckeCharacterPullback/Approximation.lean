import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Defs
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem placesResidueApproximation_holds : PlacesResidueApproximation := by
  intro ka F _ _ _ _ hF S c
  have hB := base_holds ka F hF
  choose t ht using hB.1
  obtain ⟨x, hx⟩ := hB.2.2.2.2.2.2.2.1 S c t 1 (fun V _ => ht V)
  refine ⟨x, fun w hw => lt_of_le_of_lt ?_ (ht w).1⟩
  simpa using hx w hw

end FunctionFieldLFunctionRoots
end G
end PadicSections
