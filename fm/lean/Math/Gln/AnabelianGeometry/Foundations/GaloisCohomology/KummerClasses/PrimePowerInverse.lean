import Mathlib

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem exists_natCard_eq_prime_pow₂ (p : ℕ) [Fact p.Prime] (ka : Type) [Field ka] [Finite ka] [CharP ka p] :
    ∃ d : ℕ, 1 ≤ d ∧ Nat.card ka = p ^ d := by
  have := Fintype.ofFinite ka
  obtain ⟨n, -, hn⟩ := FiniteField.card ka p
  exact ⟨n, n.2, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem one_le_pow_sub_one {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) : 1 ≤ q ^ n - 1 := by
  have : q ≤ q ^ n := Nat.le_self_pow (by omega) q
  omega

theorem not_dvd_pow_pow_sub_one {p d n : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ¬ p ∣ (p ^ d) ^ n - 1 := by
  intro h
  have h1 : p ∣ (p ^ d) ^ n := dvd_pow (dvd_pow_self p (by omega)) (by omega)
  have h2 : 1 ≤ (p ^ d) ^ n := Nat.one_le_pow _ _ (by have := hp.pos; positivity)
  have h3 := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self h2] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

theorem pow_sub_one_dvd_pow_sub_one_of_dvd₂ (q : ℕ) {m n : ℕ} (h : m ∣ n) : q ^ m - 1 ∣ q ^ n - 1 :=
  Nat.pow_sub_one_dvd_pow_sub_one q h

theorem coprime_prime_pow_mul_of_not_dvd {p d h N : ℕ} (hp : p.Prime) (hh : ¬ p ∣ h) (hN : ¬ p ∣ N) :
    Nat.Coprime (p ^ d) (h * N) := by
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd]
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
  · exact hh h1
  · exact hN h1

theorem exists_mul_pow_sub_one_dvd {q n h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hn : 1 ≤ q ^ n - 1) (hc : Nat.Coprime q (h * (q ^ n - 1))) :
    ∃ t : ℕ, 1 ≤ t ∧ h * (q ^ n - 1) ∣ q ^ (n * t) - 1 := by
  refine ⟨Nat.totient (h * (q ^ n - 1)), Nat.totient_pos.2 (by positivity), ?_⟩
  have hc' : Nat.Coprime (q ^ n) (h * (q ^ n - 1)) := Nat.Coprime.pow_left n hc
  have := Nat.ModEq.pow_totient hc'
  rw [← pow_mul] at this
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).1 this.symm

theorem exists_prime_pow_mul_eq_one_add {p a N : ℕ} (hp : p.Prime) (hN : ¬ p ∣ N) (hN1 : 1 ≤ N) :
    ∃ t k : ℕ, p ^ a * t = 1 + N * k := by
  have hc : Nat.Coprime (p ^ a) N := Nat.Coprime.pow_left a ((hp.coprime_iff_not_dvd).2 hN)
  rcases Nat.lt_or_ge 1 N with h1 | h1
  · obtain ⟨t, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
    refine ⟨t, p ^ a * t / N, ?_⟩
    have := Nat.div_add_mod (p ^ a * t) N
    rw [ht.2] at this
    omega
  · have hN' : N = 1 := by omega
    subst hN'
    exact ⟨1, p ^ a - 1, by have := Nat.one_le_pow a p hp.pos; omega⟩

end KummerReductionSourceData
end G
end PadicSections
