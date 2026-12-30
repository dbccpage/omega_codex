import Gln.ForMathlib.Complex.Holomorphic.Cauchy
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree
import Gln.ForMathlib.Polynomial.Norm.RootBound
later_mathlib

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

theorem exists_norm_eval_le_mul_one_add_norm_pow (P : MvPolynomial σ ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ‖eval ξ P‖ ≤ C * (1 + ‖ξ‖) ^ P.totalDegree := by
  refine ⟨∑ a ∈ P.support, ‖P.coeff a‖ + 1, by positivity, fun ξ ↦ ?_⟩
  have term (a) (ha : a ∈ P.support) : ∏ i, ‖ξ i‖ ^ a i ≤ (1 + ‖ξ‖) ^ P.totalDegree :=
    calc _ ≤ ∏ i, (1 + ‖ξ‖) ^ a i := by grw [norm_le_pi_norm, ← le_add_of_nonneg_left zero_le_one]
      _ = (1 + ‖ξ‖) ^ a.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ _ := pow_le_pow_right₀ (by simp) (le_totalDegree ha)
  calc ‖eval ξ P‖ ≤ ∑ a ∈ P.support, ‖P.coeff a‖ * ∏ i, ‖ξ i‖ ^ a i := by
        simpa [eval_eq'] using norm_sum_le P.support fun a ↦ P.coeff a * ∏ i, ξ i ^ a i
    _ ≤ (∑ a ∈ P.support, ‖P.coeff a‖) * (1 + ‖ξ‖) ^ P.totalDegree := by
        rw [Finset.sum_mul]
        gcongr with a ha
        exact term a ha
    _ ≤ _ := by grw [← zero_le_one, add_zero]

theorem IsHomogeneous.exists_norm_eval_le_mul_norm_pow {P : MvPolynomial σ ℂ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    ∃ C : ℝ, ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ d := by
  refine ⟨∑ α ∈ P.support, ‖P.coeff α‖, fun x ↦ ?_⟩
  have sup : ‖eval x P‖ ≤ (∑ α ∈ P.support, ‖P.coeff α‖) * (⨆ i, ‖x i‖) ^ d :=
    (NormedField.toAbsoluteValue ℂ).eval_mvPolynomial_le hP x
  grw [sup, Real.iSup_le (norm_le_pi_norm x) (norm_nonneg x)]
  exact Real.iSup_nonneg fun i ↦ norm_nonneg _

open MeasureTheory UnitAddTorus in
theorem norm_coeff_mul_pow_le {P : MvPolynomial σ ℂ} {ρ B : ℝ} (hρ : 0 ≤ ρ)
    (eval_le : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = ρ) → ‖eval z P‖ ≤ B) (ν : σ →₀ ℕ) :
    ‖P.coeff ν‖ * ρ ^ ν.degree ≤ B := by
  classical
  let F : C(UnitAddTorus σ, ℂ) :=
    ∑ m ∈ P.support, (P.coeff m * ρ ^ m.degree) • mFourier fun j ↦ m j
  have value (t : UnitAddTorus σ) : F t = eval (fun j ↦ ρ * ((t j).toCircle : ℂ)) P := by
    simp [F, mFourier, eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum, mul_assoc, AddCircle.toCircle_nsmul]
  have orthonormal (m : σ →₀ ℕ) :
      inner ℂ (mFourierLp 2 fun j ↦ (ν j : ℤ)) (mFourierLp 2 fun j ↦ (m j : ℤ)) =
        if ν = m then 1 else 0 := by
    simp [orthonormal_iff_ite.1 orthonormal_mFourier, _root_.funext_iff, ← Finsupp.ext_iff]
  have fourier_eq : mFourierCoeff F (fun j ↦ ν j) = P.coeff ν * ρ ^ ν.degree := by
    rw [← mFourierCoeff_toLp, ← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    simp +contextual [F, inner_sum, inner_smul_right, orthonormal]
  have integrand_le (t : UnitAddTorus σ) : ‖mFourier (-fun j ↦ (ν j : ℤ)) t • F t‖ ≤ B :=
    calc _ = ‖F t‖ := by simp [mFourier]
      _ ≤ B := value t ▸ eval_le _ (by simp [hρ])
  have fourier_le : ‖mFourierCoeff F fun j ↦ ν j‖ ≤ B := by
    simpa using! norm_integral_le_of_norm_le_const (μ := .pi fun _ ↦ AddCircle.haarAddCircle)
      (.of_forall integrand_le)
  simpa [fourier_eq, abs_of_nonneg hρ] using fourier_le

theorem totalDegree_le_of_norm_eval_le {P : MvPolynomial σ ℂ} {B : ℝ} {d : ℕ}
    (eval_le : ∀ ρ : ℝ, 1 ≤ ρ → ∀ z : σ → ℂ, (∀ j, ‖z j‖ = ρ) → ‖eval z P‖ ≤ B * ρ ^ d) :
    P.totalDegree ≤ d := by
  refine Finset.sup_le fun ν hν => le_of_not_gt fun (lt : d < ν.degree) => ?_
  have pos : 0 < ‖P.coeff ν‖ := norm_pos_iff.2 (mem_support_iff.1 hν)
  obtain ⟨ρ, hρ⟩ := exists_gt (max 1 (B / ‖P.coeff ν‖))
  obtain ⟨one_lt, large⟩ := max_lt_iff.1 hρ
  rw [div_lt_iff₀' pos] at large
  apply lt_irrefl (B * ρ ^ d)
  calc B * ρ ^ d < ‖P.coeff ν‖ * ρ * ρ ^ d := by gcongr
    _ = ‖P.coeff ν‖ * ρ ^ (d + 1) := by ring
    _ ≤ ‖P.coeff ν‖ * ρ ^ ν.degree := by grw [pow_le_pow_right₀ one_lt.le lt]
    _ ≤ B * ρ ^ d := norm_coeff_mul_pow_le (by positivity) (eval_le ρ one_lt.le) ν

end MvPolynomial
