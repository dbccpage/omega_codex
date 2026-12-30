import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.IteratedLeibniz
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.Coefficient
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.InverseFactorial
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.TaylorPolynomial

namespace PadicSections
namespace G

open Polynomial Finset

section
variable {A : Type} [CommRing A]

theorem truncTaylorPoly_mk_mul (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A) (a b : A) :
    Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D (a * b)) =
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D a) *
        Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D b) := by
  rw [← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (X_pow_dvd_truncTaylorPoly_mul_sub p D a b))

theorem truncTaylorPoly_mk_pow (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A) (a : A)
    (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D (a ^ n)) =
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D a) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}))]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (X_pow_dvd_truncTaylorPoly_one_sub_one p D))
  | succ n ih => rw [pow_succ, truncTaylorPoly_mk_mul, ih, pow_succ]

theorem derivation_iterate_pow_mul_eq_neg_pow (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A)
    (hD : ∀ a : A, (⇑D)^[p] a = 0) (x : A) :
    (⇑D)^[p - 1] (x ^ (p - 1) * D x) = -(D x) ^ p := by
  have hp : p.Prime := Fact.out
  have h1 := hp.one_lt
  have e : Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p}) (truncTaylorPoly p D (x ^ (p - 1) * D x)) =
      Ideal.Quotient.mk (Ideal.span {(X : A[X]) ^ p})
        (truncTaylorPoly p D x ^ (p - 1) * derivative (truncTaylorPoly p D x)) := by
    rw [truncTaylorPoly_mk_mul, truncTaylorPoly_mk_pow, map_mul, map_pow]
    congr 1
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (X_pow_dvd_truncTaylorPoly_derivation_sub_derivative p D hD x))
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at e
  have e2 := e (p - 1) (by omega)
  rw [coeff_sub, sub_eq_zero, coeff_truncTaylorPoly, if_pos (by omega), coeff_pow_mul_derivative_eq_coeff_one_pow,
    coeff_truncTaylorPoly, if_pos h1, invFactorial_one, one_mul, Function.iterate_one,
    invFactorial_char_sub_one] at e2
  linear_combination -e2

end

theorem hJac_holds : JacobsonLogDerivFormula := by
  intro A _ p _ _ D hD g
  set h : A := ((g⁻¹ : Aˣ) : A) with hh
  have hgh : (g : A) * h = 1 := by rw [hh, Units.mul_inv]
  set c : A := h ^ p with hc
  have hp : p.Prime := Fact.out
  have hDc : D c = 0 := by
    rw [hc, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hit : ∀ (k : ℕ) (y : A), (⇑D)^[k] (c * y) = c * (⇑D)^[k] y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hDc, smul_zero, add_zero,
        smul_eq_mul, Function.iterate_succ_apply']
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hhc : h = c * (g : A) ^ (p - 1) := by
    rw [hc, hq, Nat.add_sub_cancel]
    calc h = h * ((g : A) * h) ^ q := by rw [hgh, one_pow, mul_one]
      _ = h ^ (q + 1) * (g : A) ^ q := by ring
  have hf : D (g : A) * h = c * ((g : A) ^ (p - 1) * D (g : A)) := by
    rw [hhc]; ring
  rw [hf, hit, derivation_iterate_pow_mul_eq_neg_pow p D hD, ← hf, mul_pow, hc]
  ring

end G
end PadicSections
