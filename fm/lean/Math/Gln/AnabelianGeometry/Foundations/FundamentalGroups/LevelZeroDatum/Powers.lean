import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.KrullBasis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem isProfinitePow_coe_subgroup {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (x y : H)
    (a : ProfiniteInteger) (h : IsProfinitePow x a y) : IsProfinitePow (x : G) a (y : G) := by
  intro N hN hNi
  have := hN.2
  have hN'o : IsOpenNormalSubgroup (N.subgroupOf H) := ⟨hN.1.preimage continuous_subtype_val, inferInstance⟩
  have hdvd : (N.subgroupOf H).index ∣ N.index := Subgroup.relIndex_dvd_index_of_normal N H
  have hd : 0 < (N.subgroupOf H).index := Nat.pos_of_dvd_of_pos hdvd hNi
  obtain ⟨k, hk, hkm⟩ := h (N.subgroupOf H) hN'o hd
  have : NeZero N.index := ⟨hNi.ne'⟩
  refine ⟨(a.1 ⟨N.index, hNi⟩ : ZMod N.index).val, ZMod.natCast_zmod_val (n := N.index) _, ?_⟩
  have hc := a.2 ⟨(N.subgroupOf H).index, hd⟩ ⟨N.index, hNi⟩ hdvd
  have hr : ((a.1 ⟨N.index, hNi⟩ : ZMod N.index).val : ZMod (N.subgroupOf H).index) = (k : ZMod (N.subgroupOf H).index) := by
    have e1 : (k : ZMod (N.subgroupOf H).index) = a.1 ⟨(N.subgroupOf H).index, hd⟩ := hk
    rw [e1, ← hc]
    conv_rhs => rw [← ZMod.natCast_zmod_val (n := N.index) (a.1 ⟨N.index, hNi⟩)]
    exact (map_natCast (ZMod.castHom hdvd (ZMod (N.subgroupOf H).index)) _).symm
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  have hq : ∀ n : ℕ, (QuotientGroup.mk (x ^ n) : H ⧸ N.subgroupOf H) =
      QuotientGroup.mk (x ^ (n % (N.subgroupOf H).index)) := by
    intro n
    have h1 : (QuotientGroup.mk (x ^ (N.subgroupOf H).index) : H ⧸ N.subgroupOf H) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ((N.subgroupOf H).pow_index_mem x)
    conv_lhs => rw [← Nat.div_add_mod n (N.subgroupOf H).index]
    rw [pow_add, pow_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow, h1, one_pow, one_mul]
  have hmem : y⁻¹ * x ^ (a.1 ⟨N.index, hNi⟩ : ZMod N.index).val ∈ N.subgroupOf H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hq, hr, ← hq, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff]
    exact hkm
  have := Subgroup.mem_subgroupOf.1 hmem
  simpa using this

theorem levelZeroProfinitePowStable_holds : LevelZeroProfinitePowStable := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 g x g₁ x₁ a hgx hg hx
  exact partnerProfinitePowStable_holds p K D e1 t _ _ (g : HE.GK K) (g₁ : HE.GK K) x x₁ a hgx
    (isProfinitePow_coe_subgroup _ g g₁ a hg) hx

end G
end PadicSections

end
