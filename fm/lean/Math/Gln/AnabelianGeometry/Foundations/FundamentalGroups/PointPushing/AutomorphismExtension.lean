import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.Defs

noncomputable section

namespace PadicSections
namespace G

theorem ringAut_extends_to_algClosed_holds : AutExtendsToAlgClosure := by
  intro K A _ _ _ hA hAlg ψ
  have : IsAlgClosure K A := ⟨hA, hAlg⟩
  exact ⟨IsAlgClosure.equivOfEquiv A A ψ, fun y => IsAlgClosure.equivOfEquiv_algebraMap A A ψ y⟩

end G
end PadicSections
