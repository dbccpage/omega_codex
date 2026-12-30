import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusStabilizer.Statement

noncomputable section

namespace PadicSections
namespace G

theorem openNormalSubgroupsSeparate_holds : OpenNormalSubgroupsSeparate := by
  intro G _ _ _ _ _ x hx
  by_contra h
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := x)) (by simpa [eq_comm] using h)
  have hm := hx H.toSubgroup ⟨H.isOpen, inferInstance⟩
  exact hH hm rfl

theorem inv_pow_mul_pow_mem_of_index_congr {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x : G) {k k' : ℕ}
    (h : (k : ZMod N.index) = k') : (x ^ k)⁻¹ * x ^ k' ∈ N := by
  have h1 : (QuotientGroup.mk x : G ⧸ N) ^ N.index = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact N.pow_index_mem x
  have hmod : k ≡ k' [MOD N.index] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  have h2 : (QuotientGroup.mk x : G ⧸ N) ^ k = (QuotientGroup.mk x) ^ k' :=
    pow_eq_pow_iff_modEq.mpr (hmod.of_dvd (orderOf_dvd_of_pow_eq_one h1))
  rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow]; exact h2

theorem profinitePowerUnique_holds : ProfinitePowerUnique := by
  intro G _ _ _ _ _ x y y' a hy hy'
  have : y'⁻¹ * y = 1 := openNormalSubgroupsSeparate_holds G _ (fun N hN => by
    have hpos := ProfiniteIntIdempotent.idxPos N hN.1
    haveI := hN.2
    obtain ⟨k, hk, hkN⟩ := hy N hN hpos
    obtain ⟨k', hk', hk'N⟩ := hy' N hN hpos
    have hc := inv_pow_mul_pow_mem_of_index_congr N x (hk.trans hk'.symm)
    have e : y'⁻¹ * y = (y'⁻¹ * x ^ k') * ((x ^ k)⁻¹ * x ^ k')⁻¹ * (y⁻¹ * x ^ k)⁻¹ := by group
    rw [e]; exact N.mul_mem (N.mul_mem hk'N (N.inv_mem hc)) (N.inv_mem hkN))
  exact (inv_mul_eq_one.mp this).symm

theorem profinitePowersCommute_holds : ProfinitePowersCommute := by
  intro G _ _ _ _ _ x y y' a b hy hy'
  have : (y * y')⁻¹ * (y' * y) = 1 := openNormalSubgroupsSeparate_holds G _ (fun N hN => by
    have hpos := ProfiniteIntIdempotent.idxPos N hN.1
    haveI := hN.2
    obtain ⟨k, _, hkN⟩ := hy N hN hpos
    obtain ⟨k', _, hk'N⟩ := hy' N hN hpos
    have e1 : (QuotientGroup.mk y : G ⧸ N) = QuotientGroup.mk x ^ k := by
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hkN
    have e2 : (QuotientGroup.mk y' : G ⧸ N) = QuotientGroup.mk x ^ k' := by
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.mpr hk'N
    have : (QuotientGroup.mk (y * y') : G ⧸ N) = QuotientGroup.mk (y' * y) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, e1, e2, ← pow_add, ← pow_add, add_comm]
    exact QuotientGroup.eq.mp this)
  exact inv_mul_eq_one.mp this

theorem proROfOpenNormal_holds : ProROfOpenNormal := by
  intro G _ _ _ _ r z hz N hN
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (W := (N : Set G)) ⟨Subgroup.isClosed_of_isOpen N hN, hN⟩ N.one_mem
  obtain ⟨k, hk⟩ := hz H.toSubgroup ⟨H.isOpen, inferInstance⟩
  exact ⟨k, hH hk⟩

end G
end PadicSections

end
