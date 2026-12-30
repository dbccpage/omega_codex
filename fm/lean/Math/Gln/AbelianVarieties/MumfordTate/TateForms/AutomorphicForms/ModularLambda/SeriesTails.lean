import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.Defs

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

theorem summable_norm_of_series_converges_at {A : ℂ⟦X⟧} {z a : ℂ} (h : At A z a) : Summable fun j => ‖coeff j A * z ^ j‖ :=
  summable_norm_iff.2 h.summable

theorem series_value_cauchy_product {A B : ℂ⟦X⟧} {z a b : ℂ} (hA : At A z a) (hB : At B z b) : At (A * B) z (a * b) := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm_of_series_converges_at hA) (summable_norm_of_series_converges_at hB)
  have e : (fun n => coeff n (A * B) * z ^ n) = fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (coeff kl.1 A * z ^ kl.1) * (coeff kl.2 B * z ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  unfold At; rw [e]
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_of_series_converges_at hA) (summable_norm_of_series_converges_at hB)
  rw [hA.tsum_eq, hB.tsum_eq] at this
  rw [this]; exact hs.of_norm.hasSum

theorem summable_of_radius_one {A : ℂ⟦X⟧} (h : Rad A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun j => ‖coeff j A‖ * r ^ j := by
  have := summable_norm_iff.2 (h (r : ℂ) (by simpa [abs_of_nonneg h0] using h1))
  refine this.congr fun j => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

theorem power_series_tail_estimate {A : ℂ⟦X⟧} {r : ℝ} (hs : Summable fun j => ‖coeff j A‖ * r ^ j) {q a : ℂ}
    (hq : ‖q‖ ≤ r) (h : At A q a) :
    ‖a - constantCoeff A‖ ≤ ‖q‖ * ∑' j, ‖coeff (j + 1) A‖ * r ^ j := by
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply] at h1
  have hn : Summable fun j => ‖coeff (j + 1) A * q ^ (j + 1)‖ :=
    (summable_nat_add_iff 1).2 (summable_norm_of_series_converges_at h)
  have hb : Summable fun j => ‖q‖ * (‖coeff (j + 1) A‖ * r ^ j) := by
    refine Summable.mul_left _ ?_
    have hs1 := (summable_nat_add_iff 1).2 hs
    by_cases hr : r = 0
    · subst hr
      refine (summable_of_ne_finset_zero (s := {0}) fun j hj => ?_)
      simp at hj; simp [hj]
    · refine (hs1.div_const r).congr fun j => ?_
      rw [pow_succ]; field_simp
  rw [← h1.tsum_eq, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun j => ?_) hb)
  rw [norm_mul, norm_pow, pow_succ]
  have : ‖q‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hq j
  nlinarith [norm_nonneg (coeff (j + 1) A), norm_nonneg q, pow_nonneg (norm_nonneg q) j,
    mul_le_mul_of_nonneg_left this (mul_nonneg (norm_nonneg (coeff (j + 1) A)) (norm_nonneg q))]

theorem isIntegral_natCast_complex₂ (d : ℕ) : IsIntegral ℤ (d : ℂ) := isIntegral_natCast d

theorem im_div_pi_mul_I (z : ℂ) : (z / (π * I)).im = -z.re / π := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : z / (π * I) = (-I * z) / (π : ℂ) := by field_simp; ring_nf; simp [I_sq]
  rw [this, Complex.div_ofReal_im]; simp

end MumfordTateTateForms.Q.Le
