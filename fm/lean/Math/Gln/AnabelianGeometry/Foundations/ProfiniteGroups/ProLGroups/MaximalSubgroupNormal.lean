import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PGroupNormalSubgroupPrimeIndex

theorem exists_max {Q : Type} [Group Q] [Finite Q] {l : ℕ} (hl : l.Prime) (hQ : IsPGroup l Q)
    (H : Subgroup Q) (hH : H ≠ ⊤) : ∃ M : Subgroup Q, H ≤ M ∧ M.Normal ∧ M.index = l := by
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hH
  haveI := hQ.isNilpotent
  have hnorm : M.Normal := by
    have h1 := Group.normalizerCondition_of_isNilpotent (G := Q) M hM.lt_top
    have h2 := hM.2 _ h1
    exact Subgroup.normalizer_eq_top_iff.mp h2
  refine ⟨M, hHM, hnorm, ?_⟩
  haveI := hnorm
  have hQM : IsPGroup l (Q ⧸ M) := hQ.to_quotient M
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp hQM)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hM.1
    rw [← Subgroup.index_eq_one, Subgroup.index_eq_card, hk, pow_zero]
  have hdvd : l ∣ Nat.card (Q ⧸ M) := by rw [hk]; exact dvd_pow_self l hk0
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' l hdvd
  set Kq := (Subgroup.zpowers g).comap (QuotientGroup.mk' M)
  have hMK : M < Kq := by
    refine lt_of_le_of_ne (fun x hx => ?_) (fun he => ?_)
    · show (QuotientGroup.mk' M x) ∈ Subgroup.zpowers g
      rw [show (QuotientGroup.mk' M x) = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact Subgroup.one_mem _
    · obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective M g
      have hq : q ∈ Kq := Subgroup.mem_zpowers _
      rw [← he] at hq
      have : (QuotientGroup.mk' M q) = 1 := (QuotientGroup.eq_one_iff q).mpr hq
      rw [this, orderOf_one] at hg
      exact hl.one_lt.ne hg
  have hKt := hM.2 _ hMK
  have hz : Subgroup.zpowers g = ⊤ := by
    have := Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)
      (Subgroup.zpowers g)
    rw [← this]
    show Kq.map _ = ⊤
    rw [hKt, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  rw [Subgroup.index_eq_card, ← Subgroup.card_top (G := Q ⧸ M), ← hz, Nat.card_zpowers, hg]

end PGroupNormalSubgroupPrimeIndex
end G
end PadicSections
