import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.ProPQuotient
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SeparationStatements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace ProPSubgroupCharacter

open SeparationProPInputs

theorem proPChar : ProPClosedSubgroupLeKerCharacter := by
  intro p G _ _ _ _ _ hp hpq H hHc hHt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra hc
    push Not at hc
    exact hHt (eq_top_iff.2 fun y _ => hc y)
  have hO : IsOpen {u : G | x * u ∉ H} :=
    hHc.isOpen_compl.preimage (continuous_const_mul x)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    (by simpa using hx)
  let N : Subgroup G := U.toOpenSubgroup.toSubgroup
  have hNn : N.Normal := U.isNormal'
  have hNo : IsOpen (N : Set G) := U.toOpenSubgroup.isOpen'
  obtain ⟨n, hn⟩ := hpq N hNn hNo bot_le
  have : N.FiniteIndex := ⟨by rw [hn]; exact (pow_pos hp.pos n).ne'⟩
  have hcard : Nat.card (G ⧸ N) = p ^ n := by rw [← Subgroup.index_eq_card, hn]
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hp.pos n).ne')
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let Hb : Subgroup (G ⧸ N) := H.map π
  have hPG : IsPGroup p (G ⧸ N) := IsPGroup.of_card hcard
  obtain ⟨k, hk⟩ := (hPG.to_subgroup Hb).exists_card_eq
  have hxb : π x ∉ Hb := by
    rintro ⟨y, hy, he⟩
    have h1 : x⁻¹ * y ∈ N := by
      have := (QuotientGroup.eq (s := N) (a := x) (b := y)).1 he.symm
      exact this
    exact hU h1 (by simpa using hy)
  have hkn : k < n := by
    by_contra hle
    push Not at hle
    have hle2 : Nat.card Hb ≤ Nat.card (G ⧸ N) := Subgroup.card_le_card_group Hb
    have heq : Nat.card Hb = Nat.card (G ⧸ N) := by
      apply le_antisymm hle2
      rw [hcard, hk]
      exact Nat.pow_le_pow_right hp.pos hle
    have htop : Hb = ⊤ := Subgroup.card_eq_iff_eq_top Hb |>.1 heq
    exact hxb (htop ▸ Subgroup.mem_top _)
  obtain ⟨K, hKc, hHK⟩ := Sylow.exists_subgroup_card_pow_prime_le p (n := k) (m := n - 1)
    (by rw [hcard]; exact pow_dvd_pow p (Nat.sub_le n 1)) Hb hk (by omega)
  have hKi : K.index = p := by
    have h2 := K.card_mul_index
    rw [hKc, hcard] at h2
    have h3 : p ^ n = p ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h3] at h2
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h2
  have hKn : K.Normal := Subgroup.normal_of_index_eq_minFac_card
    (by rw [hKi, hcard, Nat.Prime.pow_minFac hp (by omega)])
  let e : (G ⧸ N) ⧸ K ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (p := p) ((Subgroup.index_eq_card K).symm.trans hKi) (by simp)
  let φ : G →* Multiplicative (ZMod p) :=
    e.toMonoidHom.comp ((QuotientGroup.mk' K).comp π)
  have hker : ∀ g, g ∈ φ.ker ↔ π g ∈ K := by
    intro g
    rw [MonoidHom.mem_ker]
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply Subgroup.isOpen_mono _ hNo
    intro g hg
    rw [hker]
    have : π g = 1 := (QuotientGroup.eq_one_iff g).2 hg
    rw [this]
    exact K.one_mem
  · intro y hy
    rw [hker]
    exact hHK ⟨y, hy, rfl⟩
  · intro h1
    have hs : Function.Surjective φ :=
      e.surjective.comp ((QuotientGroup.mk'_surjective K).comp (QuotientGroup.mk'_surjective N))
    obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
    rw [h1, MonoidHom.one_apply] at hg
    have : (0 : ZMod p) = 1 := by
      have := congrArg Multiplicative.toAdd hg
      simp at this
    exact zero_ne_one this

theorem galoisGroupIsProP_holds : GaloisGroupIsProP := by
  intro p g Om F E _ _ _ _ _ f C h U hUn hUo _
  have := S3Base.hypGalois h
  have : IsGalois F (S3M Om F E p) := S3Base.galois (Om := Om) (F := F) (E := E) p
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) (S3M Om F E p)
  have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective E
  have hc : Continuous r := InfiniteGalois.restrictNormalHom_continuous _
  have hle : S3N Om F E p ≤ U.comap r := by
    intro τ hτ
    rw [Subgroup.mem_comap]
    have h1 : r τ = 1 := by
      apply AlgEquiv.ext
      intro a
      apply Subtype.ext
      rw [AlgEquiv.restrictNormalHom_apply]
      exact (S3Base.ker (Om := Om) p τ).2 hτ a
    rw [h1]
    exact U.one_mem
  obtain ⟨n, hn⟩ := S3Base.isProPQuotient_placeSubgroup p h (U.comap r) (Subgroup.Normal.comap hUn r)
    (hUo.preimage hc) hle
  exact ⟨n, (Subgroup.index_comap_of_surjective U hs).symm.trans hn⟩

end ProPSubgroupCharacter
end K
end PadicSections

end
