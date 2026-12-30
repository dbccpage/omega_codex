import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.FirstChart
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.AlgebraicOverPolynomials

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem not_root_of_leading_term_dominant (Q : HPlace K' F) (R : Subalgebra K' F) (a : F) (p : R[X])
    (hp : p ≠ 0) (he : aeval a p = 0) (ha : 1 < Q.1.valuation a)
    (hc : ∀ i, Q.1.valuation (p.coeff i : F) ≤ 1)
    (hl : 1 < Q.1.valuation (p.leadingCoeff : F) * Q.1.valuation a) : False := by
  set v := Q.1.valuation with hv
  set n := p.natDegree with hn
  have hn0 : n ≠ 0 := by
    intro h0
    have hpC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hpC, aeval_C] at he
    have h1 : p.coeff 0 = 0 := Subtype.ext he
    exact hp (by rw [hpC, h1, C_0])
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
  have ha1 : 1 ≤ v a := ha.le
  have hsum : aeval a p = (∑ i ∈ Finset.range n, (p.coeff i : F) * a ^ i) +
      (p.leadingCoeff : F) * a ^ n := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ]
    simp only [Algebra.smul_def]
    rfl
  have hrest : v (∑ i ∈ Finset.range n, (p.coeff i : F) * a ^ i) ≤ v a ^ m := by
    apply Valuation.map_sum_le
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc v (p.coeff i : F) * v a ^ i ≤ 1 * v a ^ i := mul_le_mul_left (hc i) _
      _ = v a ^ i := one_mul _
      _ ≤ v a ^ m := pow_le_pow_right₀ ha1 (by omega)
  have hpos : 0 < v a ^ m := pow_pos (zero_lt_one.trans ha) m
  have htop : v a ^ m < v ((p.leadingCoeff : F) * a ^ n) := by
    rw [map_mul, map_pow, hm, pow_succ, ← mul_assoc, mul_comm (v _ * v a ^ m) (v a), ← mul_assoc,
      mul_comm (v a)]
    calc v a ^ m = 1 * v a ^ m := (one_mul _).symm
      _ < v (p.leadingCoeff : F) * v a * v a ^ m := mul_lt_mul_of_pos_right hl hpos
  have hval := Valuation.map_add_eq_of_lt_right v (lt_of_le_of_lt hrest htop)
  rw [← hsum, he, map_zero] at hval
  exact absurd hval.symm (ne_of_gt (lt_of_le_of_lt zero_le (hpos.trans htop)))

end Y
end PadicSections
