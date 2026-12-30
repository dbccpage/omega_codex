import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.AutomorphismOnDivisors

noncomputable section

namespace PadicSections
namespace G

open HE

theorem autInducesDivisorMap_holds : AutInducesDivisorMap := by
  intro p ka K _ _ _ _ _ L hL _ s hs
  letI := SubfieldInclusionAlgebra hL
  refine ⟨⟨RestrictToStableSubfield L s hs, ?_, ?_⟩, fun x => rfl, fun f D h => isDivOf_push₃ _ h⟩
  · intro c
    exact ⟨⟨s c, aut_mem_constants p s c.2⟩, Subtype.ext rfl⟩
  · intro c
    exact ⟨⟨s.symm c, aut_mem_constants p s.symm c.2⟩, Subtype.ext rfl⟩

end G
end PadicSections

end
