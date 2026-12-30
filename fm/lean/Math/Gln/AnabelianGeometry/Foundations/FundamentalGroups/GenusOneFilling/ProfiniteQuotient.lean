import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

theorem totallyDisconnectedSpace_quotient_of_isClosed₃ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (N : Subgroup E) [N.Normal] (hN : IsClosed (N : Set E)) :
    TotallyDisconnectedSpace (E ⧸ N) := by
  have : IsClosed (N : Set E) := hN
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  apply Set.eq_singleton_iff_unique_mem.2
  refine ⟨mem_connectedComponent, fun x hx => ?_⟩
  by_contra hne
  have hV : IsOpen ({x}ᶜ : Set (E ⧸ N)) := isOpen_compl_singleton
  have hU : IsOpen (((↑) : E → E ⧸ N) ⁻¹' {x}ᶜ) := hV.preimage QuotientGroup.continuous_mk
  have h1 : (1 : E) ∈ ((↑) : E → E ⧸ N) ⁻¹' {x}ᶜ := by
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, QuotientGroup.mk_one]
    exact fun h => hne h.symm
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  let H' : Subgroup (E ⧸ N) := (H.toSubgroup).map (QuotientGroup.mk' N)
  have hH'o : IsOpen (H' : Set (E ⧸ N)) := by
    have : (H' : Set (E ⧸ N)) = ((↑) : E → E ⧸ N) '' (H : Set E) := by
      ext y; simp [H']; exact Iff.rfl
    rw [this]
    exact QuotientGroup.isOpenMap_coe _ H.isOpen'
  have hcl : IsClopen (H' : Set (E ⧸ N)) := ⟨Subgroup.isClosed_of_isOpen H' hH'o, hH'o⟩
  have hsub := hcl.connectedComponent_subset (x := 1) H'.one_mem
  obtain ⟨y, hy, rfl⟩ := hsub hx
  exact hH hy rfl

theorem profiniteQuotientIsProfinite_holds : ProfiniteQuotientIsProfinite := by
  intro E _ _ _ _ _ _ N hn hN
  have := hn
  have : IsClosed (N : Set E) := hN
  have := totallyDisconnectedSpace_quotient_of_isClosed₃ N hN
  exact ⟨E ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    QuotientGroup.mk' N, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective N, QuotientGroup.ker_mk' N⟩

end GenusOneFreeBasis
end G
end PadicSections
