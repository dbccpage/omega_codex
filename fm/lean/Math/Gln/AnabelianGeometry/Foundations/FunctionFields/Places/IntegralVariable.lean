import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE]

abbrev PolynomialToFunField : E[X] →+* FE :=
  (algebraMap (RatFunc E) FE).comp (algebraMap E[X] (RatFunc E))

theorem polynomialToFunField_C (c : E) : PolynomialToFunField (FE := FE) (C c) = algebraMap E FE c := by
  simp [PolynomialToFunField, RatFunc.algebraMap_C, IsScalarTower.algebraMap_apply E (RatFunc E) FE]

omit [Algebra E FE] [IsScalarTower E (RatFunc E) FE] in
theorem polynomialToFunField_X : PolynomialToFunField (FE := FE) (X : E[X]) = algebraMap (RatFunc E) FE RatFunc.X := by
  simp [PolynomialToFunField, RatFunc.algebraMap_X]

omit [Algebra E FE] [IsScalarTower E (RatFunc E) FE] in
theorem polynomialToFunField_injective : Function.Injective (PolynomialToFunField (E := E) (FE := FE)) :=
  (algebraMap (RatFunc E) FE).injective.comp (RatFunc.algebraMap_injective E)

omit [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE] in
theorem place_valuation_const_eq_one₁₂ (V : HPlace E FE) {c : E} (hc : c ≠ 0) :
    V.1.valuation (algebraMap E FE c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap E FE c) ≠ 0 := by simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem valuation_polynomial_le_one (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) (f : E[X]) :
    V.1.valuation (PolynomialToFunField f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (V.1.valuation.map_add _ _).trans (max_le hp hq)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polynomialToFunField_C, polynomialToFunField_X, map_mul, map_pow]
    exact mul_le_one' ((V.1.valuation_le_one_iff _).2 (V.2.1 c)) (pow_le_one' hX n)

omit [IsScalarTower E (RatFunc E) FE] in
theorem all_le_one [Algebra.IsIntegral (RatFunc E) FE] (V : HPlace E FE)
    (hK : ∀ c : RatFunc E, V.1.valuation (algebraMap (RatFunc E) FE c) ≤ 1) (a : FE) :
    V.1.valuation a ≤ 1 := by
  set v := V.1.valuation
  by_contra hlt
  push Not at hlt
  set P := minpoly (RatFunc E) a
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have h0 : aeval a P = 0 := minpoly.aeval _ a
  rw [hPm.as_sum] at h0
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
  have hva : v (a ^ P.natDegree) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  have hs : v (∑ i ∈ Finset.range P.natDegree, algebraMap (RatFunc E) FE (P.coeff i) * a ^ i) <
      v (a ^ P.natDegree) := by
    refine Valuation.map_sum_lt _ hva fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc v (algebraMap (RatFunc E) FE (P.coeff i)) * v a ^ i ≤ v a ^ i :=
          mul_le_of_le_one_left' (hK _)
      _ < v a ^ P.natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
  have := Valuation.map_add_eq_of_lt_left v hs
  rw [h0, map_zero] at this
  exact hva this.symm

end
end H
end PadicSections
