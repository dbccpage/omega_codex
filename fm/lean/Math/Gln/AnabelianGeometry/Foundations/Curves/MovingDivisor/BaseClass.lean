import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Reduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem degreeZeroClassesAttained_holds : PadicSections.G.DegreeZeroClassesAttained := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp hT c₀' hc0
  have hm : (-((n : ℤ) • c₀'), c₀') ∈ WGa k' F' n := by
    rw [mem_divisorRootPairs_iff]
    refine ⟨hc0, ?_⟩
    rw [neg_add_cancel]
    exact (Prin k' F').zero_mem
  obtain ⟨D, h, hD⟩ := hT.1 _ _ hm
  exact ⟨⟨_, h⟩, hD⟩

end G
end PadicSections

end
