import Mathlib

noncomputable section

namespace PadicSections
namespace H

section
variable {F : Type} [Field F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem exists_pos_valuation_pow_eq_pow (v : Valuation F Γ) {π : F} (hπ0 : π ≠ 0) (hπ1 : v π < 1) {N : ℕ} (hN : N ≠ 0)
    (H : ∀ b : F, b ≠ 0 → ∃ z : ℤ, v b ^ N = v π ^ z) {a : F} (ha0 : a ≠ 0) (ha1 : v a < 1) :
    ∃ r : ℕ, 0 < r ∧ v a ^ N = v π ^ r := by
  obtain ⟨z, hz⟩ := H a ha0
  have hvπ : 0 < v π := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hπ0)
  have hlt : v a ^ N < 1 := pow_lt_one₀ zero_le ha1 hN
  rw [hz, zpow_lt_one_iff_right_of_lt_one₀ hvπ hπ1] at hlt
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hz, ← zpow_natCast, Int.toNat_of_nonneg hlt.le]

theorem exists_uniformizer_of_pow_mem_cyclic (v : Valuation F Γ) {π : F} (hπ0 : π ≠ 0) (hπ1 : v π < 1) {N : ℕ}
    (hN : N ≠ 0) (H : ∀ b : F, b ≠ 0 → ∃ z : ℤ, v b ^ N = v π ^ z) :
    ∃ t : F, t ≠ 0 ∧ v t < 1 ∧ (∀ a : F, v a < 1 → v a ≤ v t) ∧
      ∀ h : F, h ≠ 0 → ∃ k : ℤ, v h = v t ^ k := by
  classical
  have hvπ : 0 < v π := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hπ0)
  have hex : ∃ r : ℕ, ∃ a : F, a ≠ 0 ∧ v a < 1 ∧ v a ^ N = v π ^ r := ⟨N, π, hπ0, hπ1, rfl⟩
  obtain ⟨t, ht0, ht1, htr⟩ := Nat.find_spec hex
  set r₀ := Nat.find hex
  have hvt : 0 < v t := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 ht0)
  have hr₀ : 0 < r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h | h
    · have hlt : v t ^ N < 1 := pow_lt_one₀ zero_le ht1 hN
      rw [htr, h, pow_zero] at hlt
      exact absurd hlt (lt_irrefl 1)
    · exact h
  refine ⟨t, ht0, ht1, fun a ha => ?_, fun h hh => ?_⟩
  · by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact zero_le
    obtain ⟨r, _, hr⟩ := exists_pos_valuation_pow_eq_pow v hπ0 hπ1 hN H ha0 ha
    have hle : r₀ ≤ r := Nat.find_min' hex ⟨a, ha0, ha, hr⟩
    have h2 : v a ^ N ≤ v t ^ N := by
      rw [hr, htr]; exact pow_le_pow_of_le_one zero_le hπ1.le hle
    exact (pow_le_pow_iff_left₀ zero_le zero_le hN).1 h2
  · obtain ⟨z, hz⟩ := H h hh
    set q := z / (r₀ : ℤ)
    set s := z % (r₀ : ℤ)
    have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
    have hs1 : s < r₀ := Int.emod_lt_of_pos _ (by omega)
    have hzs : z = s + r₀ * q := (Int.emod_add_mul_ediv z r₀).symm
    set a := h * t ^ (-q)
    have ha0 : a ≠ 0 := mul_ne_zero hh (zpow_ne_zero _ ht0)
    have hva : v a ^ N = v π ^ s := by
      have e1 : (v t ^ (-q)) ^ N = v π ^ (-(r₀ * q)) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, htr, ← zpow_natCast,
          ← zpow_mul]
        ring_nf
      rw [map_mul, map_zpow₀, mul_pow, hz, e1, ← zpow_add₀ (ne_of_gt hvπ)]
      congr 1
      omega
    have hs : s = 0 := by
      by_contra hs
      have hlt : v a ^ N < 1 := by
        rw [hva]; exact (zpow_lt_one_iff_right_of_lt_one₀ hvπ hπ1).2 (by omega)
      have ha1 : v a < 1 := by
        by_contra h1
        push Not at h1
        exact absurd (one_le_pow₀ h1 : 1 ≤ v a ^ N) (not_le.2 hlt)
      have hmin := Nat.find_min hex (show s.toNat < r₀ by omega)
      exact hmin ⟨a, ha0, ha1, by rw [hva, ← zpow_natCast, Int.toNat_of_nonneg hs0]⟩
    rw [hs, zpow_zero] at hva
    have hva1 : v a = 1 := by
      apply le_antisymm
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hN).1 (by rw [hva, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hN).1 (by rw [hva, one_pow])
    refine ⟨q, ?_⟩
    have hh' : h = a * t ^ q := by
      simp only [a, mul_assoc, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero, mul_one]
    rw [hh', map_mul, hva1, one_mul, map_zpow₀]

end
end H
end PadicSections
