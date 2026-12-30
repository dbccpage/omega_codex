import Gln.AutomorphicForms.GeneralLinear.DirichletAnalysis.SeriesAndEntireFunctions

open Filter Complex Set Metric Topology MeasureTheory
noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletAnalysis_gam1
open GeneralLinearForms.DirichletAnalysis

lemma pt_le (σ : ℝ) (hσ : 1 / 2 ≤ σ) (n : ℕ) (hn : σ - 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    x ^ (σ - 1) ≤ x ^ ((1 / 2 : ℝ) - 1) + x ^ (((n : ℝ) + 1) - 1) := by
  have h1 : 0 ≤ x ^ ((1 / 2 : ℝ) - 1) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (((n : ℝ) + 1) - 1) := Real.rpow_nonneg hx.le _
  rcases le_total x 1 with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (1 / 2 : ℝ) - 1 ≤ σ - 1 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hx1 (show σ - 1 ≤ ((n : ℝ) + 1) - 1 by linarith)
    linarith

lemma normGamma_le (z : ℂ) (hz : 1 / 2 ≤ z.re) (n : ℕ) (hn : z.re - 1 ≤ n) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma (1 / 2) + Real.Gamma ((n : ℝ) + 1) := by
  rw [Complex.Gamma_eq_integral (by linarith), Complex.GammaIntegral]
  have hi1 := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 2 by norm_num)
  have hi2 := Real.GammaIntegral_convergent (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  have hg : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1) +
      Real.exp (-x) * x ^ (((n : ℝ) + 1) - 1)) (Ioi 0) := hi1.add hi2
  have hle := norm_integral_le_of_norm_le
    (f := fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) hg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 0 < x) => by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        Complex.sub_re, Complex.one_re, ← mul_add]
      exact mul_le_mul_of_nonneg_left (pt_le z.re hz n hn hx) (Real.exp_pos _).le))
  refine hle.trans (le_of_eq ?_)
  rw [integral_add hi1 hi2, Real.Gamma_eq_integral (by norm_num), Real.Gamma_eq_integral (by positivity)]

theorem main : GammaRealUpperBound := by
  refine ⟨3, fun s hs => ?_⟩
  set σ := s.re with hσ
  set n : ℕ := ⌈σ⌉₊
  have hn1 : σ ≤ n := Nat.le_ceil σ
  have hn2 : (n : ℝ) < σ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hz : 1 / 2 ≤ (s / 2).re := by
    rw [Complex.div_ofNat_re]; linarith
  have hzn : (s / 2).re - 1 ≤ n := by
    rw [Complex.div_ofNat_re]; linarith
  have hG := normGamma_le (s / 2) hz n hzn
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
    rw [Complex.div_ofNat_re, Complex.neg_re]; linarith
  have hhalf : Real.Gamma (1 / 2) ≤ 2 := by
    rw [Real.Gamma_one_half_eq]
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
  have hfac : Real.Gamma ((n : ℝ) + 1) ≤ Real.exp ((n : ℝ) * n) := by
    rw [Real.Gamma_nat_eq_factorial]
    have h1 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2 : (n : ℝ) ^ n ≤ Real.exp n ^ n :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith [Real.add_one_le_exp (n : ℝ)]) n
    rw [← Real.exp_nat_mul] at h2
    linarith
  have hnn : (n : ℝ) * n ≤ (1 + σ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  set u := (1 + σ) ^ 2
  have hu : 1 ≤ u := by nlinarith
  have he : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp : Real.exp ((n : ℝ) * n) ≤ Real.exp u := Real.exp_le_exp.mpr hnn
  have h3 : Real.exp u * Real.exp u ≤ Real.exp (3 * u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [Complex.Gammaℝ_def, norm_mul]
  calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ≤ 1 * (2 + Real.exp u) := by
        gcongr
        linarith
    _ ≤ Real.exp u * Real.exp u := by nlinarith
    _ ≤ Real.exp (3 * u) := h3

end GeneralLinearForms.Proofs₂.DirichletAnalysis_gam1
