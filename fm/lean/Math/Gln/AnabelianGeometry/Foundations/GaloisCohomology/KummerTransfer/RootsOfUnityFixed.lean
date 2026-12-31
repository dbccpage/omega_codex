import Mathlib

namespace PadicSections
namespace G
namespace RootsOfUnityFrobeniusFixed

theorem pow_modEq {R : Type} [Monoid R] {x : R} {L n : ℕ} (hx : x ^ L = 1) (hn : n ≡ 1 [MOD L]) :
    x ^ n = x := by
  have h1 : x ^ n = x ^ (n % L) := by
    conv_lhs => rw [← Nat.mod_add_div n L, pow_add, pow_mul, hx, one_pow, mul_one]
  rw [h1, hn]
  rcases Nat.lt_or_ge 1 L with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · interval_cases L
    · simp at hx ⊢
    · rw [pow_one] at hx; rw [hx, one_pow]

theorem root_fix {R : Type} [Monoid R] {p L : ℕ} {x : R} (hx : x ^ L = 1) (hc : Nat.Coprime p L)
    (K : ℕ) : x ^ (p ^ (L.totient * K)) = x := by
  apply pow_modEq hx
  rw [pow_mul]
  have := (Nat.ModEq.pow_totient hc).pow K
  rwa [one_pow] at this

theorem coprime_sub (p m : ℕ) (hp : 1 < p) (hm : 1 ≤ m) : Nat.Coprime p (p ^ m - 1) := by
  have h : Nat.Coprime (p ^ m) (p ^ m - 1) := by
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow _ _ (by omega)
    obtain ⟨q, hq⟩ : ∃ q, p ^ m = q + 1 := ⟨p ^ m - 1, by omega⟩
    rw [hq, Nat.add_sub_cancel]
    exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left q)
  exact Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) h

end RootsOfUnityFrobeniusFixed
end G
end PadicSections
