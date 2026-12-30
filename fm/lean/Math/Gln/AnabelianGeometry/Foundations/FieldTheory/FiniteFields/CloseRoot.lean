import Mathlib

namespace PadicSections
namespace G
namespace CloseRootValuation

open Polynomial

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

omit hp [CharP Ω p] in
theorem pow_mul_fix {x : Ω} {n : ℕ} (hx : x ^ p ^ n = x) (k : ℕ) : x ^ p ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem sub_fix {x y : Ω} {n : ℕ} (hx : x ^ p ^ n = x) (hy : y ^ p ^ n = y) :
    (x - y) ^ p ^ n = x - y := by
  rw [sub_pow_char_pow, hx, hy]

theorem sub_mem {x y : Ω} {n m : ℕ} (hx : x ^ p ^ n = x)
    (hy : y ^ p ^ m = y) : (x - y) ^ p ^ (n * m) = x - y := by
  apply sub_fix p (pow_mul_fix p hx m)
  rw [mul_comm]; exact pow_mul_fix p hy n

omit [CharP Ω p] hp in
theorem pow_one_eq {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Γ} {k : ℕ} (hk : k ≠ 0)
    (h : v ^ k = 1) : v = 1 := by
  rcases lt_trichotomy v 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hk))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hk))

theorem val_one (w : ValuationSubring Ω) {c : Ω} {n : ℕ} (hn : 1 ≤ n) (hc : c ^ p ^ n = c)
    (h0 : c ≠ 0) : w.valuation c = 1 := by
  have hq : 1 ≤ p ^ n - 1 + 1 := by omega
  have hpn : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have h1 : c ^ (p ^ n - 1) = 1 := by
    have : c ^ (p ^ n - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hc, one_mul]
    exact mul_right_cancel₀ h0 this
  have h2 : w.valuation c ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact pow_one_eq (by omega) h2

theorem eq_of_close (w : ValuationSubring Ω) {c d : Ω} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hc : c ^ p ^ n = c) (hd : d ^ p ^ m = d) (h : w.valuation (c - d) < 1) : c = d := by
  by_contra hne
  have := val_one p w (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (sub_mem p hc hd) (sub_ne_zero.2 hne)
  rw [this] at h; exact lt_irrefl _ h

theorem val_le (w : ValuationSubring Ω) {c : Ω} {n : ℕ} (hn : 1 ≤ n) (hc : c ^ p ^ n = c) :
    w.valuation c ≤ 1 := by
  by_cases h0 : c = 0
  · rw [h0, map_zero]; exact zero_le
  · rw [val_one p w hn hc h0]

theorem close_root [IsAlgClosed Ω] (w : ValuationSubring Ω) {y : Ω} (hy : y ∈ w) {n : ℕ}
    (hn : 1 ≤ n) (h : w.valuation (y ^ p ^ n - y) < 1) :
    ∃ c : Ω, c ^ p ^ n = c ∧ w.valuation (y - c) < 1 := by
  have hpn : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  set P : Polynomial Ω := X ^ p ^ n - X with hP
  have hmon : P.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]; exact_mod_cast (by omega : 1 < p ^ n)
  have hev := (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hmon y
  have hev' : P.eval y = y ^ p ^ n - y := by simp [hP]
  by_contra hne
  push_neg at hne
  have hall : ∀ r ∈ P.roots, w.valuation (y - r) = 1 := by
    intro r hr
    have hr' : r ^ p ^ n = r := by
      have := (mem_roots hmon.ne_zero).1 hr
      simp [hP, IsRoot, sub_eq_zero] at this
      exact this
    refine le_antisymm ?_ (hne r hr')
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (val_le p w hn hr'))
    exact (w.valuation_le_one_iff y).2 hy
  have h1 : w.valuation (P.eval y) = 1 := by
    rw [hev, map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact hall r hr
  rw [hev'] at h1
  rw [h1] at h; exact lt_irrefl _ h

end CloseRootValuation
end G
end PadicSections
