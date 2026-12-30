import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement

noncomputable section

namespace PadicSections
namespace G

open B

section InertiaFixedElements

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem inertiaClosureSubgroup_fixes_of_inertia_fixes [IsGalois L (twT k L A l S)] (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (y : twT k L A l S)
    (hy : ∀ I ∈ towerInertiaGroupsOverSet l S, ∀ g ∈ I ⊓ H, g y = y) :
    ∀ g ∈ inertiaClosureSubgroup H, g y = y := by
  set G0 : Subgroup (towerGaloisGroup₂ k L A l S) :=
    Subgroup.closure (⋃ I ∈ towerInertiaGroupsOverSet l S, ((I ⊓ H : Subgroup (towerGaloisGroup₂ k L A l S)) : Set _)) with hG0
  have h1 : G0 ≤ MulAction.stabilizer (towerGaloisGroup₂ k L A l S) y := by
    rw [hG0, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨I, hI, hgI⟩ := hg
    exact hy I hI g hgI
  set F : IntermediateField L (twT k L A l S) := IntermediateField.fixedField G0 with hF
  have hyF : y ∈ F := by
    rw [hF, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact h1 hg
  have hc : IsClosed (F.fixingSubgroup : Set (towerGaloisGroup₂ k L A l S)) :=
    InfiniteGalois.fixingSubgroup_isClosed F
  have h2 : G0 ≤ F.fixingSubgroup := (IntermediateField.le_iff_le G0 F).mp le_rfl
  have h3 : inertiaClosureSubgroup H ≤ F.fixingSubgroup :=
    Subgroup.topologicalClosure_minimal _ h2 hc
  intro g hg
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp (h3 hg) y hyF

end InertiaFixedElements

end G
end PadicSections

end
