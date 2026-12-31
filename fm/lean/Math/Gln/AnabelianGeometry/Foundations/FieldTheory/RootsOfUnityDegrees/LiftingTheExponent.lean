import Mathlib

namespace PadicSections
namespace G

theorem exists_padicValNat_pow_sub_one_eq_add (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    ∃ d c : ℕ, 0 < d ∧ ∀ n : ℕ, n ≠ 0 → padicValNat l (p ^ (n * d) - 1) = c + padicValNat l n := by
  have : Fact l.Prime := ⟨hl⟩
  have hp1 : 1 < p := hp.one_lt
  have hlp : ¬ l ∣ p := fun h => hpl ((Nat.prime_dvd_prime_iff_eq hl hp).1 h).symm
  rcases hl.eq_two_or_odd' with rfl | hodd
  · refine ⟨2, padicValNat 2 (p + 1) + padicValNat 2 (p - 1), by norm_num, fun n hn => ?_⟩
    have h := padicValNat.pow_two_sub_one (x := p) (n := n * 2) hp1 hlp (by omega)
      ⟨n, by ring⟩
    rw [padicValNat.mul hn (by norm_num), padicValNat_self] at h
    omega
  · refine ⟨l - 1, padicValNat l (p ^ (l - 1) - 1), by have := hl.two_le; omega, fun n hn => ?_⟩
    have hx : 1 < p ^ (l - 1) := Nat.one_lt_pow (by have := hl.two_le; omega) hp1
    have hd : l ∣ p ^ (l - 1) - 1 := by
      have h1 : (p : ZMod l) ^ (l - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one (by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact hlp)
      have : ((p ^ (l - 1) - 1 : ℕ) : ZMod l) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hx)]; push_cast; rw [h1]; ring
      exact (ZMod.natCast_eq_zero_iff _ _).1 this
    have hnd : ¬ l ∣ p ^ (l - 1) := fun h => hlp (hl.dvd_of_dvd_pow h)
    have h := padicValNat.pow_sub_pow (p := l) (x := p ^ (l - 1)) (y := 1) hodd hx
      (by simpa using hd) hnd hn
    rw [one_pow, ← pow_mul, mul_comm (l - 1) n] at h
    exact h

theorem exists_pow_sub_dvd_of_pow_dvd_pow_sub_one (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    ∃ c : ℕ, ∀ n : ℕ, n ≠ 0 → ∀ b : ℕ, l ^ b ∣ p ^ n - 1 → l ^ (b - c) ∣ n := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨d, c, hd, h⟩ := exists_padicValNat_pow_sub_one_eq_add p l hp hl hpl
  refine ⟨c, fun n hn b hb => ?_⟩
  have hdiv : p ^ n - 1 ∣ p ^ (n * d) - 1 := by
    rw [pow_mul]; simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (x := p ^ n) (y := 1) (n := d)
  have hne : p ^ (n * d) - 1 ≠ 0 := by
    have : 1 < p ^ (n * d) := Nat.one_lt_pow (Nat.mul_ne_zero hn (by omega)) hp.one_lt
    omega
  have hle : b ≤ padicValNat l (p ^ (n * d) - 1) :=
    (padicValNat_dvd_iff_le hne).1 (hb.trans hdiv)
  rw [h n hn] at hle
  exact (pow_dvd_pow l (by omega)).trans pow_padicValNat_dvd

end G
end PadicSections
