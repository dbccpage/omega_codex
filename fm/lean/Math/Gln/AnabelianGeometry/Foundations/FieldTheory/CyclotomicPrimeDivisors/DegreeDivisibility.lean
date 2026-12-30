import Mathlib

namespace PadicSections
namespace G

theorem exists_pow_dvd_exponent_of_pow_dvd_sub_one (q l : ℕ) (hq : q.Prime) (hl : l.Prime) (c : ℕ → ℕ)
    (hc : ∀ b, 1 ≤ b → l ^ b ∣ q ^ c b - 1) (k : ℕ) : ∃ b, 1 ≤ b ∧ l ^ k ∣ c b := by
  by_contra hno
  push Not at hno
  have hc0 : ∀ b, 1 ≤ b → c b ≠ 0 := by
    intro b hb h0
    exact hno b hb (h0 ▸ dvd_zero _)
  have hql : q ≠ l := by
    intro h
    subst h
    have h1 := hc 1 le_rfl
    rw [pow_one] at h1
    have hpos : 1 ≤ q ^ c 1 := Nat.one_le_pow _ _ hq.pos
    have h2 : q ∣ q ^ c 1 - 1 + 1 := by
      rw [Nat.sub_add_cancel hpos]
      exact dvd_pow_self q (hc0 1 le_rfl)
    have h3 : q ∣ 1 := (Nat.dvd_add_right h1).mp h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have hcop : ∀ b, Nat.Coprime q (l ^ b) :=
    fun b => Nat.Coprime.pow_right b ((Nat.coprime_primes hq hl).mpr hql)
  set M := l ^ k * (l - 1) with hM
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ l ^ k := Nat.one_le_pow _ _ hl.pos
    have h2 : 1 ≤ l - 1 := by have := hl.two_le; omega
    nlinarith
  have key : ∀ b, 1 ≤ b → l ^ b ∣ q ^ M - 1 := by
    intro b hb
    have hx1 : ((q : ZMod (l ^ b))) ^ c b = 1 := by
      have h1 : 1 ≡ q ^ c b [MOD l ^ b] :=
        (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mpr (hc b hb)
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
      push_cast at h2
      exact h2.symm
    have hx2 : ((q : ZMod (l ^ b))) ^ Nat.totient (l ^ b) = 1 := by
      have h1 := Nat.ModEq.pow_totient (hcop b)
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
      push_cast at h2
      exact h2
    have hg : ((q : ZMod (l ^ b))) ^ Nat.gcd (c b) (Nat.totient (l ^ b)) = 1 :=
      pow_gcd_eq_one.mpr ⟨hx1, hx2⟩
    have hgM : Nat.gcd (c b) (Nat.totient (l ^ b)) ∣ M := by
      rw [Nat.totient_prime_pow hl (by omega : 0 < b)]
      refine dvd_trans (by have h := gcd_mul_dvd_mul_gcd (c b) (l ^ (b - 1)) (l - 1); exact h) (mul_dvd_mul ?_ (Nat.gcd_dvd_right _ _))
      change Nat.gcd (c b) (l ^ (b - 1)) ∣ l ^ k
      obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_right (c b) (l ^ (b - 1)))
      rw [hjeq]
      apply pow_dvd_pow
      by_contra hkj
      push Not at hkj
      have h1 : l ^ j ∣ c b := hjeq ▸ Nat.gcd_dvd_left (c b) (l ^ (b - 1))
      exact hno b hb (dvd_trans (pow_dvd_pow l hkj.le) h1)
    obtain ⟨t, ht⟩ := hgM
    have hxM : ((q : ZMod (l ^ b))) ^ M = 1 := by rw [ht, pow_mul, hg, one_pow]
    have h1 : ((q ^ M : ℕ) : ZMod (l ^ b)) = ((1 : ℕ) : ZMod (l ^ b)) := by
      push_cast
      exact hxM
    have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1).symm
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).mp h2
  have hB : 2 ≤ q ^ M := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
  have h1 := key (q ^ M) (by omega)
  have h2 := Nat.le_of_dvd (by omega) h1
  have h3 : q ^ M < 2 ^ (q ^ M) := Nat.lt_two_pow_self
  have h4 : 2 ^ (q ^ M) ≤ l ^ (q ^ M) := Nat.pow_le_pow_left hl.two_le _
  omega

end G
end PadicSections
