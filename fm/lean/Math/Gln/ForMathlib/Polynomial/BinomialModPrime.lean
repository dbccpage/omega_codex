import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

theorem Nat.not_dvd_choose_of_add_one_eq {p h e H i : ℕ} [Fact p.Prime] (le : h ≤ p)
    (hH : H + 1 = h * p ^ e) (hi : i ≤ H) : ¬p ∣ H.choose i := by
  have hp : p.Prime := Fact.out
  have digit {a b} (lt : a < p) (le : b ≤ a) : ¬p ∣ a.choose b :=
    hp.coprime_iff_not_dvd.1 (hp.coprime_choose_of_lt lt le)
  induction e generalizing H i with
  | zero => exact digit (by lia) hi
  | succ e ih =>
    have dvd : p ∣ H + 1 := hH ▸ (dvd_pow_self p e.succ_ne_zero).mul_left h
    have rest : H / p + 1 = h * p ^ e := by
      rw [← Nat.succ_div_of_dvd dvd, hH, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
    have last : H % p + 1 = p := by nlinarith [Nat.div_add_mod H p, pow_succ p e]
    rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff dvd_rfl, hp.dvd_mul, not_or]
    exact ⟨digit last.le (by lia [Nat.mod_lt i hp.pos]), ih rest (Nat.div_le_div_right hi)⟩
