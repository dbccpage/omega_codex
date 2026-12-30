import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompactOpenSubgroupImage

theorem map_isOpen {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group G] [TopologicalSpace G] [T2Space G] (π : E →* G) (hπ : Continuous π)
    (hs : Function.Surjective π) (U : Subgroup E) (hU : IsOpen (U : Set E)) :
    IsOpen ((U.map π : Subgroup G) : Set G) := by
  have hO : IsOpen {x : E | π x ∈ U.map π} := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨(fun y => x * y) '' (U : Set E), ?_, isOpenMap_mul_left x _ hU, ⟨1, U.one_mem, mul_one x⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    show π (x * y) ∈ U.map π
    rw [map_mul]
    exact (U.map π).mul_mem hx (Subgroup.mem_map_of_mem π hy)
  have hC : IsClosed {x : E | π x ∉ U.map π} := by
    have : {x : E | π x ∉ U.map π} = {x : E | π x ∈ U.map π}ᶜ := rfl
    rw [this]; exact hO.isClosed_compl
  have hK : IsCompact (π '' {x : E | π x ∉ U.map π}) := hC.isCompact.image hπ
  have hEq : ((U.map π : Subgroup G) : Set G) = (π '' {x : E | π x ∉ U.map π})ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_setOf_eq, SetLike.mem_coe, not_exists, not_and]
    constructor
    · intro hy x hx hxy; exact hx (hxy ▸ hy)
    · intro h
      by_contra hy
      obtain ⟨x, rfl⟩ := hs y
      exact h x hy rfl
  rw [hEq]
  exact hK.isClosed.isOpen_compl

end CompactOpenSubgroupImage
end G
end PadicSections
