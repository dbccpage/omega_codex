import Mathlib

namespace PadicSections
namespace G
namespace ClosedProcyclicSubgroups

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem decomp (g : G) {e : ℕ} (he : 0 < e) :
    ∀ x ∈ (Subgroup.zpowers g).topologicalClosure, ∃ k < e,
      ∃ s ∈ (Subgroup.zpowers (g ^ e)).topologicalClosure, x = g ^ k * s := by
  set C : Set G := ((Subgroup.zpowers (g ^ e)).topologicalClosure : Set G)
  set T : Set G := ⋃ k ∈ Finset.range e, (fun s => g ^ k * s) '' C
  have hC : IsClosed C := Subgroup.isClosed_topologicalClosure _
  have hT : IsClosed T := by
    refine isClosed_biUnion_finset (fun k _ => ?_)
    exact (Homeomorph.mulLeft (g ^ k)).isClosedMap _ hC
  have hsub : (Subgroup.zpowers g : Set G) ⊆ T := by
    rintro x ⟨m, rfl⟩
    have hm : m = m % (e : ℤ) + (e : ℤ) * (m / (e : ℤ)) := (Int.emod_add_mul_ediv m e).symm
    have hnn : 0 ≤ m % (e : ℤ) := Int.emod_nonneg _ (by exact_mod_cast he.ne')
    have hlt : m % (e : ℤ) < e := Int.emod_lt_of_pos _ (by exact_mod_cast he)
    refine Set.mem_biUnion (x := (m % (e : ℤ)).toNat) (Finset.mem_range.2 (by omega)) ?_
    refine ⟨(g ^ e) ^ (m / (e : ℤ)), Subgroup.le_topologicalClosure _ ⟨m / (e : ℤ), rfl⟩, ?_⟩
    show g ^ (m % (e : ℤ)).toNat * (g ^ e) ^ (m / (e : ℤ)) = (fun k : ℤ => g ^ k) m
    simp only
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hm]
  intro x hx
  have hxT : x ∈ T := by
    have : closure (Subgroup.zpowers g : Set G) ⊆ T := closure_minimal hsub hT
    exact this (by rwa [← Subgroup.topologicalClosure_coe])
  obtain ⟨k, hk, s, hs, rfl⟩ := Set.mem_iUnion₂.1 hxT
  exact ⟨k, Finset.mem_range.1 hk, s, hs, rfl⟩

theorem inter (N : Subgroup G) (hN : IsClosed (N : Set G)) (g : G) {e : ℕ} (he : 0 < e)
    (hge : g ^ e ∈ N) (hk : ∀ k, 0 < k → k < e → g ^ k ∉ N) :
    ∀ x ∈ (Subgroup.zpowers g).topologicalClosure, x ∈ N →
      x ∈ (Subgroup.zpowers (g ^ e)).topologicalClosure := by
  intro x hx hxN
  obtain ⟨k, hke, s, hs, rfl⟩ := decomp g he x hx
  have hsN : s ∈ N :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hge) hN hs
  have hgk : g ^ k ∈ N := by
    have := N.mul_mem hxN (N.inv_mem hsN)
    rwa [mul_inv_cancel_right] at this
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, pow_zero, one_mul]; exact hs
  · exact absurd hgk (hk k h0 hke)

theorem map_mem {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (f : G →* G') (hf : Continuous f) (g x : G)
    (hx : x ∈ (Subgroup.zpowers g).topologicalClosure) :
    f x ∈ (Subgroup.zpowers (f g)).topologicalClosure := by
  have hle : (Subgroup.zpowers g).topologicalClosure ≤
      ((Subgroup.zpowers (f g)).topologicalClosure).comap f := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    · exact (Subgroup.isClosed_topologicalClosure _).preimage hf
  exact hle hx

theorem conj_mem (w g x : G) (hx : x ∈ (Subgroup.zpowers g).topologicalClosure) :
    w * x * w⁻¹ ∈ (Subgroup.zpowers (w * g * w⁻¹)).topologicalClosure :=
  map_mem (MulAut.conj w).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) g x hx

theorem comm [T2Space G] (g z : G) (hz : z ∈ (Subgroup.zpowers g).topologicalClosure) (n : ℕ) :
    z * g ^ n * z⁻¹ = g ^ n := by
  have hle : (Subgroup.zpowers g).topologicalClosure ≤ Subgroup.centralizer {g ^ n} := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
      intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
      exact (Commute.pow_left (Commute.refl g) n).eq
    · exact Set.isClosed_centralizer _
  have h := (Subgroup.mem_centralizer_iff.mp (hle hz)) (g ^ n) (Set.mem_singleton _)
  rw [← h, mul_inv_cancel_right]

end ClosedProcyclicSubgroups
end G
end PadicSections
