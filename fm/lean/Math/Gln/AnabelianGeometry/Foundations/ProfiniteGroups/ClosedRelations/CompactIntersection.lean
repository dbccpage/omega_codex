import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.Defs

namespace PadicSections
namespace G

theorem isClosed_of_saturated_isOpen_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) (hN : IsOpen (N : Set G)) (S : Set G)
    (h : ∀ a z : G, a⁻¹ * z ∈ N → z ∈ S → a ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  refine ⟨{z | y⁻¹ * z ∈ N}, ?_, (continuous_const_mul y⁻¹).isOpen_preimage _ hN, ?_⟩
  · intro z hz hzS
    exact hy (h y z hz hzS)
  · show y⁻¹ * y ∈ N
    rw [inv_mul_cancel]
    exact N.one_mem

theorem eq_of_forall_openNormal_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (a b : G)
    (h : ∀ N : Subgroup G, IsOpenNormalSubgroup N → a⁻¹ * b ∈ N) : a = b := by
  by_contra hab
  have h1 : (1 : G) ∈ ({a⁻¹ * b}ᶜ : Set G) := by
    intro h1
    apply hab
    have : a⁻¹ * b = 1 := (Set.mem_singleton_iff.mp h1).symm
    exact inv_mul_eq_one.mp this
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl h1
  exact hH (h H.toSubgroup ⟨H.isOpen, inferInstance⟩) rfl

theorem exists_mem_iInter_of_openNormal {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X]
    [CompactSpace X] (C : {N : Subgroup G // IsOpenNormalSubgroup N} → Set X)
    (mono : ∀ i j : {N : Subgroup G // IsOpenNormalSubgroup N}, i.1 ≤ j.1 → C i ⊆ C j)
    (ne : ∀ i, (C i).Nonempty) (cl : ∀ i, IsClosed (C i)) : ∃ x, ∀ i, x ∈ C i := by
  have hdir : Directed (· ⊇ ·) C := by
    intro i j
    have := i.2.2
    have := j.2.2
    let k : {N : Subgroup G // IsOpenNormalSubgroup N} :=
      ⟨i.1 ⊓ j.1, ⟨by rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1, inferInstance⟩⟩
    exact ⟨k, mono k i inf_le_left, mono k j inf_le_right⟩
  have : Nonempty {N : Subgroup G // IsOpenNormalSubgroup N} :=
    ⟨⟨⊤, ⟨by rw [Subgroup.coe_top]; exact isOpen_univ, inferInstance⟩⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir ne
    (fun i => (cl i).isCompact) cl
  exact ⟨x, Set.mem_iInter.mp hx⟩

end G
end PadicSections
