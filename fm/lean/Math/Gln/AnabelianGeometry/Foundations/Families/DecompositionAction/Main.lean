import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DecompositionAction.Existence

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDatumAction

theorem decompositionActsOnCurve_holdsB : DecompositionActsOnCurve := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy u _ D
  have hp : Fact p.Prime := ⟨hy.1⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact DecompositionCurveAction.main D

end FrobeniusDatumAction
end G
end PadicSections
