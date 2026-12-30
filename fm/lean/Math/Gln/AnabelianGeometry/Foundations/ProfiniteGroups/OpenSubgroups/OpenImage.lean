import Mathlib

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
theorem isOpen_map_inf_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] (D A : Subgroup (G × G)) (φ : G × G →* G) (hφ : Continuous φ)
    (hD : IsClosed (D : Set (G × G))) (hA : IsOpen (A : Set (G × G)))
    (hDo : IsOpen ((D.map φ : Subgroup G) : Set G)) : IsOpen (((D ⊓ A).map φ : Subgroup G) : Set G) := by
  set M := (D ⊓ A).map φ with hMdef
  set N := D.map φ with hNdef
  have hMc : IsClosed (M : Set G) := by
    have h1 : IsClosed ((D ⊓ A : Subgroup (G × G)) : Set (G × G)) := by
      simpa using hD.inter (Subgroup.isClosed_of_isOpen A hA)
    have : (M : Set G) = φ '' ((D ⊓ A : Subgroup (G × G)) : Set (G × G)) := Subgroup.coe_map _ _
    rw [this]; exact (h1.isCompact.image hφ).isClosed
  have : A.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen A hA
    exact Subgroup.finiteIndex_of_finite_quotient
  have : N.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen N hDo
    exact Subgroup.finiteIndex_of_finite_quotient
  have hle : M ≤ N := Subgroup.map_mono inf_le_left
  have hsub : (A.subgroupOf D).map (φ.subgroupMap D) = M.subgroupOf N := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_inf, hMdef]
    constructor
    · rintro ⟨⟨x, hxD⟩, hxA, hxy⟩
      refine ⟨x, ⟨hxD, hxA⟩, ?_⟩
      exact congrArg Subtype.val hxy
    · rintro ⟨x, ⟨hxD, hxA⟩, hxy⟩
      refine ⟨⟨x, hxD⟩, hxA, ?_⟩
      exact Subtype.ext hxy
  have hfi : (M.subgroupOf N).index ≠ 0 := by
    rw [← hsub]
    have := Subgroup.index_map_dvd (A.subgroupOf D) (MonoidHom.subgroupMap_surjective φ D)
    exact fun h0 => (Subgroup.FiniteIndex.index_ne_zero (H := A.subgroupOf D)) (Nat.eq_zero_of_zero_dvd (h0 ▸ this))
  have : M.FiniteIndex := by
    refine ⟨?_⟩
    rw [← Subgroup.relIndex_mul_index hle]
    exact mul_ne_zero hfi (Subgroup.FiniteIndex.index_ne_zero)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex M hMc

end AffineCurveCorrespondences
end G
end PadicSections
