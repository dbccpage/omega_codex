import Mathlib

open Filter Topology Polynomial

namespace PadicSections
namespace Y

variable {q : ℕ} [Fact q.Prime]

theorem norm_natCast_padicComplex_eq_padic (n : ℕ) : ‖(n : ℂ_[q])‖ = ‖(n : ℚ_[q])‖ := by
  rw [← PadicComplex.norm_extends']
  simp

theorem norm_natCast_padicComplex_le_one₂ (n : ℕ) : ‖(n : ℂ_[q])‖ ≤ 1 := by
  rw [norm_natCast_padicComplex_eq_padic]
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

theorem one_div_le_norm_natCast_padicComplex (n : ℕ) (hn : 0 < n) : 1 / (n : ℝ) ≤ ‖(n : ℂ_[q])‖ := by
  rw [norm_natCast_padicComplex_eq_padic]
  have h1 : ‖(n : ℚ_[q])‖ = padicNorm q (n : ℚ) := by
    rw [← Padic.eq_padicNorm]; simp
  rw [h1, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn.ne')]
  rw [padicValRat.of_nat]
  have hd : q ^ padicValNat q n ≤ n := Nat.le_of_dvd hn pow_padicValNat_dvd
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  rw [zpow_neg, zpow_natCast, one_div]
  push_cast
  apply inv_anti₀ (by positivity)
  exact_mod_cast hd

theorem norm_inv_natCast_padicComplex_le (n : ℕ) (hn : 0 < n) : ‖((n : ℂ_[q]))⁻¹‖ ≤ n := by
  rw [norm_inv]
  have h := one_div_le_norm_natCast_padicComplex (q := q) n hn
  have hpos : (0 : ℝ) < ‖(n : ℂ_[q])‖ := lt_of_lt_of_le (by positivity) h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_le_comm₀ hpos hn']
  simpa [one_div] using h


noncomputable def PadicComplexTruncatedLogPolynomial (N : ℕ) : ℂ_[q][X] :=
  ∑ n ∈ Finset.range N, C ((-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹) * X ^ (n + 1)

theorem padicComplexTruncatedLogPolynomial_eval (N : ℕ) (u : ℂ_[q]) : (PadicComplexTruncatedLogPolynomial N).eval u =
    ∑ n ∈ Finset.range N, (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * u ^ (n + 1) := by
  simp [PadicComplexTruncatedLogPolynomial, eval_finsetSum]

theorem padicComplexTruncatedLogPolynomial_deriv (N : ℕ) : derivative (PadicComplexTruncatedLogPolynomial (q := q) N) = ∑ n ∈ Finset.range N, (-X) ^ n := by
  rw [PadicComplexTruncatedLogPolynomial, derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel]
  have h : ((n + 1 : ℕ) : ℂ_[q]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (-1 : ℂ_[q]) ^ n * (((n + 1 : ℕ) : ℂ_[q]))⁻¹ * ((n + 1 : ℕ) : ℂ_[q]) = (-1) ^ n := by
    field_simp
  rw [h2, neg_pow (X : ℂ_[q][X])]
  simp

theorem padicComplexTruncatedLogPolynomial_geom (N : ℕ) : (1 + X) * derivative (PadicComplexTruncatedLogPolynomial (q := q) N) = 1 - (-X) ^ N := by
  rw [padicComplexTruncatedLogPolynomial_deriv, show (1 + X : ℂ_[q][X]) = 1 - (-X) by ring, mul_neg_geom_sum]

theorem padicComplexTruncatedLogPolynomial_natDeg (N : ℕ) : (PadicComplexTruncatedLogPolynomial (q := q) N).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro n hn
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.1 hn)

noncomputable def PrincipalUnitProductPolynomial (y : ℂ_[q]) : ℂ_[q][X] := C (1 + y) * X + C y

noncomputable def TruncatedLogAdditivityDefect (N : ℕ) (y : ℂ_[q]) : ℂ_[q][X] :=
  (PadicComplexTruncatedLogPolynomial N).comp (PrincipalUnitProductPolynomial y) - PadicComplexTruncatedLogPolynomial N - C ((PadicComplexTruncatedLogPolynomial N).eval y)

theorem truncatedLogAdditivityDefect_key (N : ℕ) (y : ℂ_[q]) :
    (1 + X) * derivative (TruncatedLogAdditivityDefect N y) = (-X) ^ N - (-PrincipalUnitProductPolynomial y) ^ N := by
  have hQ : derivative (PrincipalUnitProductPolynomial y) = C (1 + y) := by simp [PrincipalUnitProductPolynomial]
  have h1 : (1 + X) * C (1 + y) = 1 + PrincipalUnitProductPolynomial y := by
    simp only [PrincipalUnitProductPolynomial, map_add, map_one]; ring
  have h2 : (1 + PrincipalUnitProductPolynomial y) * (derivative (PadicComplexTruncatedLogPolynomial N)).comp (PrincipalUnitProductPolynomial y) = 1 - (-PrincipalUnitProductPolynomial y) ^ N := by
    have := congrArg (fun p => p.comp (PrincipalUnitProductPolynomial y)) (padicComplexTruncatedLogPolynomial_geom (q := q) N)
    simpa [mul_comp, add_comp, sub_comp, pow_comp, neg_comp] using this
  simp only [TruncatedLogAdditivityDefect, derivative_sub, derivative_comp, hQ, derivative_C, sub_zero]
  rw [mul_sub, ← mul_assoc, h1, h2, padicComplexTruncatedLogPolynomial_geom]
  ring

theorem truncatedLogAdditivityDefect_eval (N : ℕ) (x y : ℂ_[q]) : (TruncatedLogAdditivityDefect N y).eval x =
    (PadicComplexTruncatedLogPolynomial N).eval (x + y + x * y) - (PadicComplexTruncatedLogPolynomial N).eval x - (PadicComplexTruncatedLogPolynomial N).eval y := by
  simp only [TruncatedLogAdditivityDefect, eval_sub, eval_comp, eval_C, PrincipalUnitProductPolynomial, eval_add, eval_mul, eval_X]
  congr 3; ring

theorem truncatedLogAdditivityDefect_zero (N : ℕ) (y : ℂ_[q]) : (TruncatedLogAdditivityDefect N y).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, truncatedLogAdditivityDefect_eval]; simp [padicComplexTruncatedLogPolynomial_eval]

theorem truncatedLogAdditivityDefect_natDeg (N : ℕ) (y : ℂ_[q]) : (TruncatedLogAdditivityDefect N y).natDegree ≤ N := by
  have hQ : (PrincipalUnitProductPolynomial y).natDegree ≤ 1 := by
    unfold PrincipalUnitProductPolynomial
    exact (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _ |>.trans natDegree_X_le) (by simp))
  unfold TruncatedLogAdditivityDefect
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ (padicComplexTruncatedLogPolynomial_natDeg N))) (by simp))
  exact natDegree_comp_le.trans (by nlinarith [padicComplexTruncatedLogPolynomial_natDeg (q := q) N])

end Y
end PadicSections
