import Mathlib

namespace PadicSections
namespace G
namespace OrderModPrimePower

theorem ord_pos (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    0 < orderOf (p : ZMod (l ^ b)) := by
  have hcop : Nat.Coprime p (l ^ b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
  have hu : IsUnit (p : ZMod (l ^ b)) := (ZMod.isUnit_iff_coprime p (l ^ b)).2 hcop
  exact hu.isOfFinOrder.orderOf_pos

theorem dvd_pow_ord (p l b : ℕ) (hp : p.Prime) :
    l ^ b ∣ p ^ orderOf (p : ZMod (l ^ b)) - 1 := by
  have h1 : ((p ^ orderOf (p : ZMod (l ^ b)) : ℕ) : ZMod (l ^ b)) = ((1 : ℕ) : ZMod (l ^ b)) := by
    push_cast; exact pow_orderOf_eq_one _
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  have hle : 1 ≤ p ^ orderOf (p : ZMod (l ^ b)) := Nat.one_le_pow _ _ hp.pos
  exact (Nat.modEq_iff_dvd' hle).1 (by
    unfold Nat.ModEq; rw [h2])

theorem ord_dvd_tot (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    orderOf (p : ZMod (l ^ b)) ∣ Nat.totient (l ^ b) := by
  have hcop : Nat.Coprime p (l ^ b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
  apply orderOf_dvd_of_pow_eq_one
  have h := Nat.ModEq.pow_totient hcop
  have := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  push_cast at this
  exact this

theorem big (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (c : ℕ) :
    ∃ b, 1 ≤ b ∧ l ^ c ∣ orderOf (p : ZMod (l ^ b)) := by
  refine ⟨p * l ^ c, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero (pow_ne_zero _ hl.ne_zero)), ?_⟩
  set b := p * l ^ c with hb
  set o := orderOf (p : ZMod (l ^ b)) with ho
  have hopos : 0 < o := ord_pos p l b hp hl hpl
  by_contra hnd
  obtain ⟨v, d, hld, hod⟩ := Nat.exists_eq_pow_mul_and_not_dvd hopos.ne' l hl.ne_one
  have hdcop : Nat.Coprime d l := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hld))
  have htot : o ∣ l ^ (b - 1) * (l - 1) := by
    have := ord_dvd_tot p l b hp hl hpl
    rwa [Nat.totient_prime_pow hl (Nat.mul_pos hp.pos (pow_pos hl.pos c))] at this
  have hd : d ∣ l - 1 := by
    have : d ∣ l ^ (b - 1) * (l - 1) := Dvd.dvd.trans (Dvd.intro_left _ hod.symm) htot
    exact (Nat.Coprime.pow_right (b - 1) hdcop).dvd_of_dvd_mul_left this
  have hdl : d < l := lt_of_le_of_lt (Nat.le_of_dvd (by have := hl.two_le; omega) hd) (by have := hl.two_le; omega)
  have hvc : v < c := by
    by_contra hcv'
    have hcv := not_lt.1 hcv'
    exact hnd (hod ▸ Dvd.dvd.mul_right (pow_dvd_pow l hcv) d)
  have holt : o < l ^ c := by
    calc o = l ^ v * d := hod
      _ < l ^ v * l := Nat.mul_lt_mul_of_pos_left hdl (pow_pos hl.pos v)
      _ = l ^ (v + 1) := (pow_succ l v).symm
      _ ≤ l ^ c := Nat.pow_le_pow_right hl.pos hvc
  have h1 : l ^ b < p ^ o := by
    have hdv := dvd_pow_ord p l b hp
    have hle : 1 ≤ p ^ o := Nat.one_le_pow _ _ hp.pos
    have hne : p ^ o - 1 ≠ 0 := by
      have : 1 < p ^ o := Nat.one_lt_pow hopos.ne' hp.one_lt
      omega
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdv
    omega
  have h2 : p ^ o ≤ p ^ (l ^ c) := Nat.pow_le_pow_right hp.pos holt.le
  have h3 : p ^ (l ^ c) ≤ l ^ b := by
    calc p ^ (l ^ c) ≤ (2 ^ p) ^ (l ^ c) := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ b := by rw [← pow_mul]
      _ ≤ l ^ b := Nat.pow_le_pow_left hl.two_le _
  omega

end OrderModPrimePower
end G
end PadicSections
