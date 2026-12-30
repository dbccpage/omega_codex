import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem exists_pos_pow_mem_open_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (s : G) :
    ∃ e : ℕ, 1 ≤ e ∧ s ^ e ∈ H := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  obtain ⟨i, j, hij, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => ((s ^ n : G) : G ⧸ H))
  have key : ∀ a b : ℕ, a < b → ((s ^ a : G) : G ⧸ H) = ((s ^ b : G) : G ⧸ H) →
      ∃ e : ℕ, 1 ≤ e ∧ s ^ e ∈ H := by
    intro a b hab h
    refine ⟨b - a, by omega, ?_⟩
    have h2 := QuotientGroup.eq.1 h
    have h3 : s ^ b = s ^ a * s ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rwa [h3, inv_mul_cancel_left] at h2
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

theorem map_eq_one_of_mem_closure_zpowers {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] (H : Subgroup G) (hH : IsOpen (H : Set G)) (s : G) (e : ℕ)
    (he : 1 ≤ e) (hse : s ^ e ∈ H) (hmin : ∀ r : ℕ, 1 ≤ r → r < e → s ^ r ∉ H)
    (ch : H →* M) (hch : IsOpen (ch.ker : Set H)) (h1 : ch ⟨s ^ e, hse⟩ = 1) :
    ∀ g : H, (g : G) ∈ (Subgroup.zpowers s).topologicalClosure → ch g = 1 := by
  intro g hg
  set F : Set H := (fun h : H => g⁻¹ * h) ⁻¹' (ch.ker : Set H) with hF
  have hFo : IsOpen F := hch.preimage (continuous_const.mul continuous_id)
  have hO : IsOpen ((Subtype.val : H → G) '' F) := hH.isOpenMap_subtype_val F hFo
  have hgO : (g : G) ∈ (Subtype.val : H → G) '' F :=
    ⟨g, by simp [hF], rfl⟩
  have hg' : (g : G) ∈ closure ((Subgroup.zpowers s : Subgroup G) : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hg
  obtain ⟨x, ⟨h, hhF, rfl⟩, hx⟩ := mem_closure_iff.1 hg' _ hO hgO
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hgh : ch g = ch h := by
    have : ch (g⁻¹ * h) = 1 := hhF
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  rw [hgh]
  have he0 : (0 : ℤ) < e := by exact_mod_cast he
  have hdec : s ^ n = (s ^ e) ^ (n / e) * s ^ (n % (e : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
  have hr0 : n % (e : ℤ) = 0 := by
    by_contra hr
    have hr1 : 0 ≤ n % (e : ℤ) := Int.emod_nonneg _ he0.ne'
    have hr2 : n % (e : ℤ) < e := Int.emod_lt_of_pos _ he0
    have hmem : s ^ (n % (e : ℤ)) ∈ H := by
      have : s ^ (n % (e : ℤ)) = ((s ^ e) ^ (n / e))⁻¹ * s ^ n := by
        rw [hdec, inv_mul_cancel_left]
      rw [this, hn]
      exact H.mul_mem (H.inv_mem (H.zpow_mem hse _)) h.2
    apply hmin (n % (e : ℤ)).toNat (by omega) (by omega)
    rwa [← zpow_natCast, Int.toNat_of_nonneg hr1]
  have hh : h = (⟨s ^ e, hse⟩ : H) ^ (n / e) := by
    apply Subtype.ext
    rw [SubgroupClass.coe_zpow, ← hn, hdec, hr0, zpow_zero, mul_one]
  rw [hh, map_zpow, h1, one_zpow]

end G
end PadicSections

end
