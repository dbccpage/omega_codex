import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.SumMembership
import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.PowerBasis

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem int_mul_add_ne_of_lt_of_ne {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) {m n : ℤ}
    (h : m * N + i = n * N + j) : False := by
  have h2 : (m - n) * (N : ℤ) = (j : ℤ) - i := by linarith
  rcases lt_trichotomy (m - n) 0 with hlt | heq | hgt
  · have : (m - n) * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
    omega
  · rw [heq, zero_mul] at h2; omega
  · have : (N : ℤ) ≤ (m - n) * (N : ℤ) := by nlinarith
    omega

theorem valuation_radical_terms_ne (W : ValuationSubring A) (F : IntermediateField E A) {t z : A}
    (htv : W.valuation t < 1)
    (hpar : ∀ x ∈ F, x ≠ 0 → ∃ n : ℤ, W.valuation x = W.valuation t ^ n)
    {N : ℕ} (hz : z ^ N = t) (a : ℕ → A) (ha : ∀ i, a i ∈ F) {i j : ℕ} (hi : i < N)
    (hj : j < N) (hij : i ≠ j) (hfi : a i * z ^ i ≠ 0) (hfj : a j * z ^ j ≠ 0) :
    W.valuation (a i * z ^ i) ≠ W.valuation (a j * z ^ j) := by
  intro heq
  have hz0 : z ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have : 0 < j := by omega
      exact hfj (by simp [zero_pow (by omega : j ≠ 0)])
    · exact hfi (by simp [zero_pow (by omega : i ≠ 0)])
  have ht0 : t ≠ 0 := by rw [← hz]; exact pow_ne_zero _ hz0
  have hai : a i ≠ 0 := left_ne_zero_of_mul hfi
  have haj : a j ≠ 0 := left_ne_zero_of_mul hfj
  obtain ⟨m, hm⟩ := hpar _ (ha i) hai
  obtain ⟨n, hn⟩ := hpar _ (ha j) haj
  set γ := W.valuation t with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]; exact pos_iff_ne_zero.mpr (by simpa using ht0)
  have hpow : ∀ k, (a k * z ^ k) ^ N = a k ^ N * t ^ k := by
    intro k; rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hz]
  have h1 : W.valuation (a i * z ^ i) ^ N = W.valuation (a j * z ^ j) ^ N := by rw [heq]
  rw [← map_pow, ← map_pow, hpow, hpow, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    hm, hn, ← hγ] at h1
  have h2 : γ ^ (m * N + i : ℤ) = γ ^ (n * N + j : ℤ) := by
    rw [zpow_add₀ hγ0.ne', zpow_add₀ hγ0.ne', zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      zpow_natCast, zpow_natCast]
    exact h1
  exact int_mul_add_ne_of_lt_of_ne hi hj hij (zpow_right_injective₀ hγ0 htv.ne h2)

end G
end PadicSections
