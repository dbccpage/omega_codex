import Mathlib

namespace PadicSections
namespace G

theorem pGroup_exists_normal_relIndex_prime {Q : Type} [Group Q] [Finite Q] {l : ℕ} (hl : l.Prime)
    (hQ : IsPGroup l Q) (K : Subgroup Q) (hK : K ≠ ⊤) :
    ∃ K' : Subgroup Q, K ≤ K' ∧ K.relIndex K' = l ∧ (K.subgroupOf K').Normal := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQ
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup K)
  have hlt : Nat.card K < Nat.card Q := by
    refine lt_of_le_of_ne (Subgroup.card_le_card_group K) fun h => hK ?_
    exact Subgroup.eq_top_of_card_eq K h
  have hnm : n < m := by
    rw [hn, hm] at hlt
    exact (Nat.pow_lt_pow_iff_right hl.one_lt).1 hlt
  have hdvd : l ^ (n + 1) ∣ Nat.card Q := by
    rw [hm]; exact Nat.pow_dvd_pow l hnm
  obtain ⟨K', hK', hle⟩ := Sylow.exists_subgroup_card_pow_succ hdvd hn
  have hcard : Nat.card (K.subgroupOf K') = Nat.card K := by
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have hidx : K.relIndex K' = l := by
    have h1 := Subgroup.card_mul_index (K.subgroupOf K')
    rw [hcard, hn, hK'] at h1
    unfold Subgroup.relIndex
    have hpos : 0 < l ^ n := pow_pos hl.pos n
    rw [pow_succ] at h1
    exact (Nat.eq_of_mul_eq_mul_left hpos h1)
  refine ⟨K', hle, hidx, ?_⟩
  apply Subgroup.normal_of_index_eq_minFac_card
  change K.relIndex K' = _
  rw [hidx, hK', Nat.Prime.pow_minFac hl (Nat.succ_ne_zero n)]

end G
end PadicSections
