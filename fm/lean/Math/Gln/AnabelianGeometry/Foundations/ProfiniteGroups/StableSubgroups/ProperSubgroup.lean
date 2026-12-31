import Mathlib

namespace PadicSections
namespace G

theorem exists_character_ker_ge_of_isPGroup {l : ℕ} (hl : l.Prime) {P : Type} [Group P] [Finite P] (hP : IsPGroup l P)
    (H : Subgroup P) (hH : H ≠ ⊤) :
    ∃ ψ : P →* Multiplicative (ZMod l), ψ ≠ 1 ∧ H ≤ ψ.ker := by
  have : Fact l.Prime := ⟨hl⟩
  have := hP.isNilpotent
  obtain hM | ⟨M, hMc, hHM⟩ := eq_top_or_exists_le_coatom H
  · exact absurd hM hH
  have hNC := Group.normalizerCondition_of_isNilpotent (G := P)
  have hMn : M.Normal := by
    have hlt : M < Subgroup.normalizer (M : Set P) := hNC M hMc.lt_top
    have htop : Subgroup.normalizer (M : Set P) = ⊤ := hMc.2 _ hlt
    exact Subgroup.normalizer_eq_top_iff.mp htop
  have := hMn
  haveI : Fintype (P ⧸ M) := Fintype.ofFinite _
  have hQ : IsPGroup l (P ⧸ M) := hP.to_quotient M
  have hnt : Nontrivial (P ⧸ M) := by
    rw [QuotientGroup.nontrivial_iff]; exact hMc.1
  obtain ⟨k, hk⟩ := hQ.exists_card_eq
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk
    exact (Finite.one_lt_card_iff_nontrivial.mpr hnt).ne' hk
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card (G := P ⧸ M) l (by
    rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self l hk0)
  have hK : Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers q) = ⊤ := by
    apply hMc.2
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply]
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · intro he
      obtain ⟨p0, rfl⟩ := QuotientGroup.mk'_surjective M q
      have : p0 ∈ M := by
        rw [he]; exact Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)
      have h1 : (QuotientGroup.mk' M) p0 = 1 := (QuotientGroup.eq_one_iff p0).mpr this
      rw [h1, orderOf_one] at hq
      exact hl.one_lt.ne hq
  have hZ : Subgroup.zpowers q = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨p0, rfl⟩ := QuotientGroup.mk'_surjective M y
    have : p0 ∈ Subgroup.comap (QuotientGroup.mk' M) (Subgroup.zpowers q) := by
      rw [hK]; exact Subgroup.mem_top _
    exact this
  have hcard : Nat.card (P ⧸ M) = l := by
    rw [← Subgroup.card_top (G := P ⧸ M), ← hZ, Nat.card_zpowers, hq]
  have hcard2 : Nat.card (Multiplicative (ZMod l)) = l := by
    have : NeZero l := ⟨hl.ne_zero⟩
    rw [Nat.card_eq_fintype_card]; simp
  let e := mulEquivOfPrimeCardEq hcard hcard2
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), ?_, ?_⟩
  · intro h1
    apply hMc.1
    rw [eq_top_iff]
    intro x _
    have hx := DFunLike.congr_fun h1 x
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, MulEquiv.coe_toMonoidHom] at hx
    have : (QuotientGroup.mk' M) x = 1 := by
      rw [← map_one e] at hx; exact e.injective hx
    exact (QuotientGroup.eq_one_iff x).mp this
  · intro x hx
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).mpr (hHM hx)
    rw [h1, map_one]

end G
end PadicSections
