import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open Polynomial Polynomial.Bivariate

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem bivariate_coeff_coeff_swap (q : K[X][X]) (i j : ℕ) :
    ((swap q).coeff i).coeff j = (q.coeff j).coeff i := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

theorem natDegree_coeff_le_natDegree_swap (p : K[X][X]) (i : ℕ) :
    (p.coeff i).natDegree ≤ (swap p).natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have h := bivariate_coeff_coeff_swap (swap p) i j
  rw [swap_swap_apply] at h
  rw [h, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

theorem aevalAeval_eq_sum_of_natDegree_le (x y : F) (p : K[X][X]) (M : ℕ) (h1 : p.natDegree ≤ M)
    (h2 : ∀ i, (p.coeff i).natDegree ≤ M) :
    aevalAeval (R := K) x y p = ∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      algebraMap K F ((p.coeff q.1).coeff q.2) * y ^ q.1 * x ^ q.2 := by
  conv_lhs => rw [p.as_sum_range' (M + 1) (by omega)]
  rw [map_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
    aeval_eq_sum_range' (p := p.coeff i) (n := M + 1) (by have := h2 i; omega), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]
  ring

theorem bivariateCoefficient_fin {a b : F} (N : ℕ) (p : K[X][X]) (hev : aevalAeval (R := K) b⁻¹ a⁻¹ p = 0)
    (h0 : constantCoeff (constantCoeff p) ≠ 0) (h1 : p.natDegree ≤ N + 1)
    (h2 : ∀ i, (p.coeff i).natDegree ≤ N + 1) : ∃ c : ℕ × ℕ → K, c (0, 0) ≠ 0 ∧
      ∑ q ∈ Finset.range (N + 2) ×ˢ Finset.range (N + 2),
        algebraMap K F (c q) * a⁻¹ ^ q.1 * b⁻¹ ^ q.2 = 0 := by
  refine ⟨fun q => (p.coeff q.1).coeff q.2, ?_, ?_⟩
  · show (p.coeff 0).coeff 0 ≠ 0
    rwa [constantCoeff_apply, constantCoeff_apply] at h0
  · exact (aevalAeval_eq_sum_of_natDegree_le b⁻¹ a⁻¹ p (N + 1) h1 h2).symm.trans hev

end UltralimitFunctionField
end G
end PadicSections
