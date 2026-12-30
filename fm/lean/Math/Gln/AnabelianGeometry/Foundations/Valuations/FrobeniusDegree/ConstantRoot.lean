import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.ConstantLemmas

namespace PadicSections
namespace G
namespace FrobeniusRatioValuation

open GeomSumConstantValues

variable {E : Type} [Field E]

theorem lt_one_iff (W : ValuationSubring E) (a : E) :
    W.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ W := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀]
    have h0 : W.valuation a ≠ 0 := by simpa using ha
    constructor
    · intro h h'
      have := one_le_inv₀ (pos_iff_ne_zero.2 h0) |>.2 h.le
      have h2 : (W.valuation a)⁻¹ = 1 := le_antisymm h' this
      rw [inv_eq_one] at h2; rw [h2] at h; exact lt_irrefl _ h
    · intro h
      push_neg at h
      have := (one_lt_inv₀ (pos_iff_ne_zero.2 h0)).1 h
      exact this

theorem keep_lt_one (W : ValuationSubring E) (y : E ≃+* E) (hy : ∀ a, y a ∈ W ↔ a ∈ W) (a : E)
    (ha : W.valuation a < 1) : W.valuation (y a) < 1 := by
  rw [lt_one_iff] at ha ⊢
  rcases ha with ha | ha
  · left; simp [ha]
  · right; rw [← map_inv₀, hy]; exact ha

theorem const_mem (p : ℕ) [Fact p.Prime] (W : ValuationSubring E) (c : E)
    (hc : ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c) : c ∈ W := by
  by_cases h0 : c = 0
  · simp [h0]
  obtain ⟨n, hn, hcn⟩ := hc
  rw [← W.valuation_le_one_iff, val_const_one p W c h0 n hn hcn]

end FrobeniusRatioValuation
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusRatioValuation

open GeomSumConstantValues Polynomial

variable {E : Type} [Field E]

theorem valuation_eq_one_of_pow_eq_one₂ (W : ValuationSubring E) (x : E) (k : ℕ) (hk : k ≠ 0)
    (hx : (W.valuation x) ^ k = 1) : W.valuation x = 1 := by
  rcases lt_trichotomy (W.valuation x) 1 with h | h | h
  · exfalso
    have := pow_lt_one₀ zero_le' h hk
    rw [hx] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have := one_lt_pow₀ h hk
    rw [hx] at this; exact lt_irrefl _ this

theorem cop_pow_sub (p j : ℕ) (hp : 1 ≤ p ^ j) (hj : 1 ≤ j) : Nat.Coprime p (p ^ j - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd p (p ^ j - 1) ∣ p ^ j := (Nat.gcd_dvd_left _ _).trans (dvd_pow_self p (by omega))
  have h2 := Nat.gcd_dvd_right p (p ^ j - 1)
  have := Nat.dvd_sub h1 h2
  rwa [Nat.sub_sub_self hp, Nat.dvd_one] at this

theorem const_root (p : ℕ) [Fact p.Prime] (c g : E) (hc : ∃ k, 1 ≤ k ∧ c ^ (p ^ k) = c)
    (hc0 : c ≠ 0) (j : ℕ) (hj : 1 ≤ j) (hg : g ^ (p ^ j - 1) = c) :
    ∃ k, 1 ≤ k ∧ g ^ (p ^ k) = g := by
  obtain ⟨k, hk, hck⟩ := hc
  have hp := (Fact.out : p.Prime)
  have hpk : 2 ≤ p ^ k := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk)
  have hpj : 2 ≤ p ^ j := le_trans hp.two_le (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj)
  have hc1 : c ^ (p ^ k - 1) = 1 := by
    have : c ^ (p ^ k - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hck, one_mul]
    exact mul_right_cancel₀ hc0 this
  set R := (p ^ j - 1) * (p ^ k - 1) with hR
  have hg1 : g ^ R = 1 := by rw [hR, pow_mul, hg, hc1]
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 (by
    rw [hR]; exact Nat.mul_ne_zero (by omega) (by omega))
  have hcop : Nat.Coprime p R := by
    rw [hR]
    exact Nat.Coprime.mul_right (cop_pow_sub p j (by omega) hj) (cop_pow_sub p k (by omega) hk)
  refine ⟨Nat.totient R, Nat.totient_pos.2 (by omega), ?_⟩
  have hmod := Nat.ModEq.pow_totient hcop
  rw [pow_eq_pow_mod _ hg1, hmod, ← pow_eq_pow_mod _ hg1, pow_one]

end FrobeniusRatioValuation
end G
end PadicSections
