import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

theorem constantsMemDiscRing_holds : ConstantsMemDiscRing := by
  intro E _ O F _ _ Fb _ _ G W c
  have hA : algebraMap E F (c : E) ∈ G.A := (G.int_iff _).2 c.2
  refine ⟨hA, ?_, fun V _ => V.2.1 _⟩
  rw [Defs_red_mem G hA, G.res_const _ c.2]
  exact W.2.1 _

end K
end G
end PadicSections
