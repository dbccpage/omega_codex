import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Quotient
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

theorem exists_open_normal_subset_nhds_one_quotient {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (hH : ∀ U ∈ nhds (1 : H), ∃ V : Subgroup H, V.Normal ∧ IsOpen (V : Set H) ∧ (V : Set H) ⊆ U)
    (K : Subgroup H) [K.Normal] (hK : IsClosed (K : Set H)) :
    ∀ U ∈ nhds (1 : H ⧸ K), ∃ V : Subgroup (H ⧸ K), V.Normal ∧ IsOpen (V : Set (H ⧸ K)) ∧
      (V : Set (H ⧸ K)) ⊆ U := by
  intro U hU
  have hO : ((↑) : H → H ⧸ K) ⁻¹' U ∈ nhds (1 : H) :=
    (QuotientGroup.continuous_mk (N := K)).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hVn, hVo, hVU⟩ := hH _ hO
  refine ⟨V.map (QuotientGroup.mk' K), Subgroup.Normal.map hVn _ (QuotientGroup.mk'_surjective K), ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ hVo
  · rw [Subgroup.coe_map]
    rintro _ ⟨v, hv, rfl⟩
    exact hVU hv
theorem of_profinite {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] :
    ∀ U ∈ nhds (1 : H), ∃ V : Subgroup H, V.Normal ∧ IsOpen (V : Set H) ∧ (V : Set H) ⊆ U := by
  intro U hU
  obtain ⟨t, htU, hto, ht1⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hto ht1
  exact ⟨V.toSubgroup, V.isNormal', V.isOpen', fun x hx => htU (hV hx)⟩
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
