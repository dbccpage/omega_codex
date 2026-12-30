import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLogarithm.TruncatedPolynomials

open Filter Topology Polynomial

namespace PadicSections
namespace Y

variable {q : ℕ} [Fact q.Prime]

theorem norm_sub_le_max_padicComplex₄ (a b : ℂ_[q]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem R_coeff (N m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) {y : ℂ_[q]} (hy : ‖y‖ ≤ r)
    (hy1 : ‖y‖ < 1) : ‖((-X) ^ N - (-PrincipalUnitProductPolynomial y) ^ N).coeff m‖ * r ^ m ≤ r ^ N := by
  have h1y : ‖1 + y‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hy1.ne')]
    simp [hy1.le]
  have hne : (1 + y) ≠ 0 := by intro h; rw [h, norm_zero] at h1y; exact zero_ne_one h1y
  set c : ℂ_[q] := y * (1 + y)⁻¹ with hc
  have hcn : ‖c‖ = ‖y‖ := by rw [hc, norm_mul, norm_inv, h1y]; simp
  have hQ : -PrincipalUnitProductPolynomial y = C (-(1 + y)) * (X + C c) := by
    rw [PrincipalUnitProductPolynomial, show C y = C (1 + y) * C c by rw [← C_mul, hc]; congr 1; field_simp]
    rw [C_neg]; ring
  have hQN : ((-PrincipalUnitProductPolynomial y) ^ N).coeff m = (-(1 + y)) ^ N * (c ^ (N - m) * (N.choose m : ℂ_[q])) := by
    rw [hQ, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  have hXN : ((-X : ℂ_[q][X]) ^ N).coeff m = if m = N then (-1) ^ N else 0 := by
    rw [neg_pow (X : ℂ_[q][X]), ← C_1, ← C_neg, ← C_pow, coeff_C_mul_X_pow]
  rw [coeff_sub, hQN, hXN]
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_max_padicComplex₄ _ _) hrm).trans ?_
  rw [max_mul_of_nonneg _ _ hrm]
  refine max_le ?_ ?_
  · split_ifs with h
    · subst h; simp
    · simp; exact pow_nonneg hr0 N
  · by_cases hmN : m ≤ N
    · rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, h1y, one_pow, one_mul, hcn]
      calc ‖y‖ ^ (N - m) * ‖(N.choose m : ℂ_[q])‖ * r ^ m ≤ r ^ (N - m) * 1 * r ^ m := by
            gcongr
            exact norm_natCast_padicComplex_le_one₂ _
        _ = r ^ N := by rw [mul_one, pow_sub_mul_pow r hmN]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; exact pow_nonneg hr0 N

theorem norm_coeff_derivative_truncatedLogAdditivityDefect_le (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {y : ℂ_[q]} (hy : ‖y‖ ≤ r)
    (hy1 : ‖y‖ < 1) (m : ℕ) : ‖(derivative (TruncatedLogAdditivityDefect N y)).coeff m‖ * r ^ m ≤ r ^ N := by
  have hk := truncatedLogAdditivityDefect_key N y
  set D := derivative (TruncatedLogAdditivityDefect N y)
  have h0 : D.coeff 0 = ((-X) ^ N - (-PrincipalUnitProductPolynomial y) ^ N).coeff 0 := by
    rw [← hk]; simp [add_mul, coeff_add]
  have hs : ∀ j, D.coeff (j + 1) = ((-X) ^ N - (-PrincipalUnitProductPolynomial y) ^ N).coeff (j + 1) - D.coeff j := by
    intro j; rw [← hk]; simp [add_mul, coeff_add, coeff_X_mul]
  induction m with
  | zero => rw [h0]; exact R_coeff N 0 hr0 hy hy1
  | succ j ih =>
    rw [hs]
    have hrj : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 _
    refine (mul_le_mul_of_nonneg_right (norm_sub_le_max_padicComplex₄ _ _) hrj).trans ?_
    rw [max_mul_of_nonneg _ _ hrj]
    refine max_le (R_coeff N (j + 1) hr0 hy hy1) ?_
    calc ‖D.coeff j‖ * r ^ (j + 1) = (‖D.coeff j‖ * r ^ j) * r := by ring
      _ ≤ r ^ N * 1 := by gcongr
      _ = r ^ N := mul_one _

theorem truncatedLogAdditivityDefect_bound (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x y : ℂ_[q]} (hx : ‖x‖ ≤ r)
    (hy : ‖y‖ ≤ r) (hy1 : ‖y‖ < 1) : ‖(TruncatedLogAdditivityDefect N y).eval x‖ ≤ N * r ^ (N + 1) := by
  rw [eval_eq_sum_range' (n := N + 1) (Nat.lt_succ_of_le (truncatedLogAdditivityDefect_natDeg N y))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  rcases k with _ | j
  · rw [truncatedLogAdditivityDefect_zero]; simp; positivity
  · have hjN : j + 1 ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hcd := coeff_derivative (TruncatedLogAdditivityDefect N y) j
    have hne : ((j : ℂ_[q]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hc : (TruncatedLogAdditivityDefect N y).coeff (j + 1) =
        (derivative (TruncatedLogAdditivityDefect N y)).coeff j * (((j + 1 : ℕ) : ℂ_[q]))⁻¹ := by
      rw [hcd]; push_cast; field_simp
    rw [hc, norm_mul, norm_mul, norm_pow]
    have hD := norm_coeff_derivative_truncatedLogAdditivityDefect_le N hr0 hr1 hy hy1 j
    have hinv := norm_inv_natCast_padicComplex_le (q := q) (j + 1) (Nat.succ_pos j)
    have hxp : ‖x‖ ^ (j + 1) ≤ r ^ (j + 1) := pow_le_pow_left₀ (norm_nonneg _) hx _
    calc ‖(derivative (TruncatedLogAdditivityDefect N y)).coeff j‖ * ‖(((j + 1 : ℕ) : ℂ_[q]))⁻¹‖ * ‖x‖ ^ (j + 1)
        ≤ ‖(derivative (TruncatedLogAdditivityDefect N y)).coeff j‖ * ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) := by gcongr
      _ = (‖(derivative (TruncatedLogAdditivityDefect N y)).coeff j‖ * r ^ j) * ((j + 1 : ℕ) : ℝ) * r := by ring
      _ ≤ r ^ N * (N : ℝ) * r := by gcongr
      _ = N * r ^ (N + 1) := by ring

end Y
end PadicSections
