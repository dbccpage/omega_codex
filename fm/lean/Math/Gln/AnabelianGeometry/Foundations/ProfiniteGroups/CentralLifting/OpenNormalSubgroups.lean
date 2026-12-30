import Mathlib

namespace PadicSections
namespace G

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

theorem exists_open_normal_notMem_of_ne_one (z : G) (hz : z ≠ 1) :
    ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧ z ∉ V := by
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := z)) (by simpa [eq_comm] using hz)
  exact ⟨H.toSubgroup, H.isNormal', H.isOpen, fun h => hH h rfl⟩

theorem mem_closure_of_forall_open_normal (S : Set G) (x : G)
    (h : ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) → ∃ s ∈ S, x⁻¹ * s ∈ V) :
    x ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro N hN
  have h1 : (fun y => x * y) ⁻¹' N ∈ nhds (1 : G) := by
    apply (continuous_const_mul x).continuousAt.preimage_mem_nhds
    simpa using hN
  obtain ⟨O, hON, hO, h1O⟩ := mem_nhds_iff.1 h1
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  obtain ⟨s, hs, hsx⟩ := h H.toSubgroup H.isNormal' H.isOpen
  refine ⟨s, ?_, hs⟩
  have := hON (hH hsx)
  simpa using this


theorem pow_prime_pow_mem_closure_zpowers_key (l : ℕ) (hl : l.Prime)
    (hP : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (c z : G) (hz : z ∈ closure (Subgroup.zpowers c : Set G)) (hz1 : z ≠ 1) :
    ∃ k : ℕ, c ^ (l ^ k) ∈ closure (Subgroup.zpowers z : Set G) := by
  obtain ⟨U, hUn, hUo, hzU⟩ := exists_open_normal_notMem_of_ne_one z hz1
  obtain ⟨k, hk⟩ := hP U hUn hUo
  have hcU : c ^ (l ^ k) ∈ U := by rw [← hk]; exact Subgroup.pow_index_mem U c
  refine ⟨k, mem_closure_of_forall_open_normal _ _ (fun V hVn hVo => ?_)⟩
  have hWn : (V ⊓ U).Normal := Subgroup.normal_inf_normal V U
  have hWo : IsOpen ((V ⊓ U : Subgroup G) : Set G) := by
    rw [Subgroup.coe_inf]; exact hVo.inter hUo
  obtain ⟨e, he⟩ := hP (V ⊓ U) hWn hWo
  have hcW : c ^ (l ^ e) ∈ V ⊓ U := by rw [← he]; exact Subgroup.pow_index_mem _ c
  obtain ⟨m, hm⟩ : ∃ m : ℤ, z⁻¹ * c ^ m ∈ V ⊓ U := by
    have ho : IsOpen ((fun y => z⁻¹ * y) ⁻¹' ((V ⊓ U : Subgroup G) : Set G)) :=
      hWo.preimage (continuous_const_mul _)
    obtain ⟨y, hy1, hy2⟩ := (mem_closure_iff.1 hz) _ ho (by simp)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy2
    exact ⟨m, hy1⟩
  have hmU : c ^ m ∉ U := by
    intro h
    apply hzU
    have : z = c ^ m * (z⁻¹ * c ^ m)⁻¹ := by group
    rw [this]
    exact mul_mem h (inv_mem ((inf_le_right : V ⊓ U ≤ U) hm))
  have hndvd : ¬ ((l ^ k : ℕ) : ℤ) ∣ m := by
    rintro ⟨t, rfl⟩
    apply hmU
    rw [zpow_mul, zpow_natCast]
    exact zpow_mem hcU t
  set g := Int.gcd m ((l ^ e : ℕ) : ℤ) with hgdef
  have hg : g ∣ l ^ e := by
    have := Int.gcd_dvd_right (a := m) (b := ((l ^ e : ℕ) : ℤ))
    exact Int.natCast_dvd_natCast.1 this
  obtain ⟨v, hv, hgv⟩ := (Nat.dvd_prime_pow hl).1 hg
  have hvk : v ≤ k := by
    by_contra hvk
    apply hndvd
    have h1 : (l ^ k : ℕ) ∣ l ^ v := pow_dvd_pow l (by omega)
    have h2 : ((g : ℕ) : ℤ) ∣ m := Int.gcd_dvd_left (a := m) (b := ((l ^ e : ℕ) : ℤ))
    rw [hgv] at h2
    exact (Int.natCast_dvd_natCast.2 h1).trans h2
  set A := Int.gcdA m ((l ^ e : ℕ) : ℤ)
  set B := Int.gcdB m ((l ^ e : ℕ) : ℤ)
  have hbz : ((g : ℕ) : ℤ) = m * A + ((l ^ e : ℕ) : ℤ) * B := Int.gcd_eq_gcd_ab _ _
  have key : ((l ^ k : ℕ) : ℤ) = (m * A + ((l ^ e : ℕ) : ℤ) * B) * ((l ^ (k - v) : ℕ) : ℤ) := by
    rw [← hbz, hgv, ← Nat.cast_mul, ← pow_add]
    congr 2
    omega
  refine ⟨z ^ (A * ((l ^ (k - v) : ℕ) : ℤ)), Subgroup.zpow_mem_zpowers _ _, ?_⟩
  apply (inf_le_left : V ⊓ U ≤ V)
  rw [← QuotientGroup.eq]
  have hx : ((c : G ⧸ (V ⊓ U)) ^ (((l ^ e : ℕ) : ℤ))) = 1 := by
    rw [zpow_natCast, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hcW
  have hzq : (z : G ⧸ (V ⊓ U)) = (c : G ⧸ (V ⊓ U)) ^ m := by
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq]; exact hm
  rw [QuotientGroup.mk_zpow, hzq, QuotientGroup.mk_pow, ← zpow_natCast, key, add_mul, zpow_add,
    mul_assoc m, zpow_mul, mul_assoc, zpow_mul _ ((l ^ e : ℕ) : ℤ), hx, one_zpow, mul_one,
    ← zpow_mul]

end

end G
end PadicSections
