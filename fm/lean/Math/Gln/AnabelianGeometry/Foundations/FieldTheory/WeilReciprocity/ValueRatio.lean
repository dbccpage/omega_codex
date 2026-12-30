import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.NormPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.WeilReciprocity.RootsOfUnityComparison

noncomputable section

namespace PadicSections
namespace G
namespace OrbitPolynomialValues

open HE LineArithmeticStep ChebotarevFiniteFieldSplit FrobeniusOrbitProductShift FrobeniusPowerPeriod NormPowerSymbol FrobeniusFixedUnit Polynomial

variable {A : Type} [Field A]

theorem frobeniusOrbitPolynomial_eval (q d : ℕ) (a w : A) :
    (gq q d a).eval w = ∏ i ∈ Finset.range d, (w - a ^ (q ^ i)) := by
  simp [gq, eval_prod]

theorem frobeniusOrbitPolynomial_natDegree (q d : ℕ) (a : A) : (gq q d a).natDegree = d := by
  unfold gq
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem u_eq (q d : ℕ) (w₀ : A) (w₁ : Option A) (a : A) :
    ∏ i ∈ Finset.range d, fz w₀ w₁ (a ^ (q ^ i)) =
      (gq q d a).eval w₀ / w₁.elim 1 fun w => (gq q d a).eval w := by
  cases w₁ with
  | none => simp [fz, frobeniusOrbitPolynomial_eval]
  | some w => simp [fz, frobeniusOrbitPolynomial_eval, Finset.prod_div_distrib]

theorem hv_ratio_eq_eval_pow_div (p : ℕ) [Fact p.Prime] (g g' : Polynomial (RatFuncZModClosure p)) (w₀ : RatFuncZModClosure p)
    (w₁ : Option (RatFuncZModClosure p)) :
    hv p g g' w₀ / (w₁.map (hv p g g')).getD 1 =
      (g.eval w₀ / w₁.elim 1 fun w => g.eval w) ^ g'.natDegree /
        (g'.eval w₀ / w₁.elim 1 fun w => g'.eval w) ^ g.natDegree := by
  cases w₁ with
  | none => simp [hv]
  | some w =>
    simp only [hv, Option.map_some, Option.getD_some, Option.elim_some]
    rw [div_pow, div_pow]
    ring

end OrbitPolynomialValues
end G
end PadicSections
