import Mathlib

namespace PadicSections
namespace G

theorem exists_valuation_pow_mul_zpow_eq_one : ∀ (A : Type) [Field A] (W : ValuationSubring A) (r : ℕ), 2 ≤ r →
    ∀ (y s : A), y ≠ 0 → s ≠ 0 →
    ∀ (M N : ℕ) (k : ℤ), 1 ≤ N → N ≤ M → W.valuation y ^ N = (W.valuation s ^ (r ^ M)) ^ k →
      ∃ n : ℕ, ¬ r ∣ n ∧ ∃ c : ℤ, W.valuation (y ^ n * s ^ c) = 1 := by
  intro A _ W r hr y s hy hs M N k hN hNM h
  obtain ⟨α, n, hn, hNeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : N ≠ 0) r (by omega)
  have hn0 : n ≠ 0 := by rintro rfl; simp at hNeq; omega
  have hαr : α < r ^ α := Nat.lt_pow_self (by omega)
  have hα : α ≤ M := by
    have : r ^ α ≤ N := by rw [hNeq]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn0)
    omega
  refine ⟨n, hn, -(k * ((r ^ (M - α) : ℕ) : ℤ)), ?_⟩
  set a := W.valuation y with had
  set b := W.valuation s with hbd
  have hb0 : b ≠ 0 := (Valuation.ne_zero_iff _).mpr hs
  have hMα : r ^ (M - α) * r ^ α = r ^ M := by rw [← pow_add, Nat.sub_add_cancel hα]
  have h' : a ^ ((N : ℕ) : ℤ) = b ^ (((r ^ M : ℕ) : ℤ) * k) := by
    rw [zpow_natCast, h, ← zpow_natCast b (r ^ M), ← zpow_mul]
  have e1 : (n : ℤ) * ((r ^ α : ℕ) : ℤ) = ((N : ℕ) : ℤ) := by rw [hNeq]; push_cast; ring
  have e2 : ((r ^ M : ℕ) : ℤ) * k + (-(k * ((r ^ (M - α) : ℕ) : ℤ))) * ((r ^ α : ℕ) : ℤ) = 0 := by
    rw [← hMα]; push_cast; ring
  have hz : (a ^ (n : ℤ) * b ^ (-(k * ((r ^ (M - α) : ℕ) : ℤ)))) ^ (r ^ α) = 1 := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, e1, h', ← zpow_add₀ hb0, e2, zpow_zero]
  have hpos : r ^ α ≠ 0 := pow_ne_zero _ (by omega)
  have hz1 : a ^ (n : ℤ) * b ^ (-(k * ((r ^ (M - α) : ℕ) : ℤ))) = 1 := by
    rcases lt_trichotomy (a ^ (n : ℤ) * b ^ (-(k * ((r ^ (M - α) : ℕ) : ℤ)))) 1 with hl | he | hg
    · exact absurd hz (ne_of_lt (pow_lt_one₀ zero_le hl hpos))
    · exact he
    · exact absurd hz (ne_of_gt (one_lt_pow₀ hg hpos))
  rw [map_mul, map_pow, map_zpow₀, ← had, ← hbd, ← zpow_natCast a n]
  exact hz1

end G
end PadicSections
