import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem FiniteSetEulerFactors.factor_ne_zero (p : Nat.Primes) {x s : ℂ} (hx : ‖x‖ ≤ 1) (hs : 0 < s.re) : 1 - x * ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : ‖x * ((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  have h2 : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by simpa using hs)
  rw [norm_mul] at h1
  nlinarith [norm_nonneg x, norm_nonneg (((p : ℕ) : ℂ) ^ (-s))]

theorem FiniteSetEulerFactors.fac_add (e e' : Multiset (Nat.Primes × ℂ)) (s : ℂ) : fac (e + e') s = fac e s * fac e' s := by
  simp [fac]

end GeneralLinearForms.LanglandsGroupStatements
