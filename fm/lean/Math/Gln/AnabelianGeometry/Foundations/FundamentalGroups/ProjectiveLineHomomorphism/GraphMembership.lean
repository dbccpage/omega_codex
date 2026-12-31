import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.AbstractFunctionField

namespace PadicSections
namespace G

theorem inv_mul_mem_of_inv_mul_pow_mem {G : Type} [Group G] (N : Subgroup G) [N.Normal] (hN : 0 < N.index)
    (x t : G) (k : ℕ) (hk : (k : ZMod N.index) = 1) (h : x⁻¹ * t ^ k ∈ N) : x⁻¹ * t ∈ N := by
  have hk' : k % N.index = 1 % N.index := by
    have := (ZMod.natCast_eq_natCast_iff' k 1 N.index).mp (by simpa using hk)
    exact this
  have hpow : t ^ N.index ∈ N := Subgroup.pow_index_mem N t
  have hsplit : t ^ k = t ^ (k % N.index) * (t ^ N.index) ^ (k / N.index) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have h2 : x⁻¹ * t ^ (k % N.index) ∈ N := by
    have hm : ((t ^ N.index) ^ (k / N.index))⁻¹ ∈ N := N.inv_mem (N.pow_mem hpow _)
    have := N.mul_mem h hm
    rwa [hsplit, ← mul_assoc, mul_inv_cancel_right] at this
  by_cases h1 : N.index = 1
  · rw [Subgroup.index_eq_one] at h1
    rw [h1]; exact Subgroup.mem_top _
  · have : 1 % N.index = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hk', this, pow_one] at h2
    exact h2

theorem eq_one_of_mem_open_normal_subgroups {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (z : G)
    (hz : ∀ N : Subgroup G, IsOpenNormalSubgroup N → 0 < N.index → z ∈ N) : z = 1 := by
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := ({z}ᶜ : Set G)) isOpen_compl_singleton (by simpa [eq_comm] using hne)
  have : Subgroup.FiniteIndex H.toOpenSubgroup.toSubgroup :=
    H.toOpenSubgroup.finiteIndex_of_finite_quotient
  have hi : 0 < (H.toSubgroup).index := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  have := hz H.toSubgroup ⟨H.isOpen', H.isNormal'⟩ hi
  exact hH this rfl

theorem graphMemOfExponentOne_holds : PadicSections.G.GraphMemOfExponentOne := by
  intro G' G _ _ _ _ MD h01 th a hF ha g
  obtain ⟨hTG, hC, hTD⟩ := h01.isProfinite₂
  obtain ⟨x, hx, hCC⟩ := hF.1 g
  have key : x⁻¹ * th g = 1 := by
    apply eq_one_of_mem_open_normal_subgroups
    intro N hN hi
    have := hN.2
    obtain ⟨k, hk, hmem⟩ := hx N hN hi
    exact inv_mul_mem_of_inv_mul_pow_mem N hi x (th g) k (by rw [hk]; exact ha _) hmem
  have : x = th g := by
    have := congrArg (x * ·) key
    simpa using this.symm
  rw [← this]; exact hCC

end G
end PadicSections
