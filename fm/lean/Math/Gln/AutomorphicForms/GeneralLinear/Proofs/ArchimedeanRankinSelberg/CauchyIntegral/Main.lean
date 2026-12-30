import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.CauchyIntegral.DifferenceQuotient

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CauchyIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open Set GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy

theorem hbd (F : ℂ → ℂ) (a b C c : ℝ) (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (c * |s.im|)) (s : ℂ) (hs1 : a < s.re) (hs2 : s.re < b)
    (x y : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ b) (hy : 2 * |s.im| + |c| + 2 ≤ |y|) :
    ‖GG' F s ((x : ℂ) + y * I)‖ ≤ Real.exp ((b - a) ^ 2) * (|C| + ‖F s‖) * Real.exp (-|y|) := by
  have h1 : 1 ≤ |y - s.im| := by
    have := abs_sub_abs_le_abs_sub y s.im
    linarith [abs_nonneg s.im, abs_nonneg c]
  have h2 : |y - s.im| ≤ ‖(x : ℂ) + y * I - s‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I - s); simpa using this
  have hne : (x : ℂ) + y * I ≠ s := by
    intro h; rw [h, sub_self, norm_zero] at h2; linarith
  rw [Gne F s _ hne, norm_div, norm_mul, nk]
  have h3 := norm_sub_le_exp_on_vertical_line F a b C c hb s hs1 hs2 x y hx1 hx2
  have h4 : (x - s.re) ^ 2 ≤ (b - a) ^ 2 := by
    rw [← sq_abs (x - s.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
  have h5 : |c| * |y| - (y - s.im) ^ 2 ≤ -|y| := by
    have e1 : y * s.im ≤ |y| * |s.im| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    nlinarith [abs_nonneg y, abs_nonneg s.im, abs_nonneg c, sq_nonneg s.im]
  have hK : 0 ≤ |C| + ‖F s‖ := by positivity
  calc ‖F ((x : ℂ) + y * I) - F s‖ * Real.exp ((x - s.re) ^ 2 - (y - s.im) ^ 2) / ‖(x : ℂ) + y * I - s‖
      ≤ (|C| + ‖F s‖) * Real.exp (|c| * |y|) * Real.exp ((x - s.re) ^ 2 - (y - s.im) ^ 2) / 1 := by
        gcongr
        linarith
    _ = (|C| + ‖F s‖) * Real.exp ((x - s.re) ^ 2 + (|c| * |y| - (y - s.im) ^ 2)) := by
        rw [div_one, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (|C| + ‖F s‖) * Real.exp ((b - a) ^ 2 + -|y|) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

theorem main : St_cau := by
  intro F a b C c hab hF hb s hs1 hs2
  have hxa : a - s.re ≠ 0 := by intro h; linarith
  have hxb : b - s.re ≠ 0 := by intro h; linarith
  obtain ⟨ia1, ia2⟩ := integrable_gaussian_cauchy_kernel F a b C c hF hb s hs1 hs2 a le_rfl hab.le hxa
  obtain ⟨ib1, ib2⟩ := integrable_gaussian_cauchy_kernel F a b C c hF hb s hs1 hs2 b hab.le le_rfl hxb
  have ga : (fun y : ℝ => GG' F s ((a : ℂ) + y * I)) = fun y : ℝ => (F ((a : ℂ) + y * I) - F s) * Complex.exp (((a : ℂ) + y * I - s) ^ 2) / ((a : ℂ) + y * I - s) := by
    funext y; exact Gne F s _ (fun h => add_mul_I_sub_ne_zero a y s hxa (by rw [h, sub_self]))
  have gbb : (fun y : ℝ => GG' F s ((b : ℂ) + y * I)) = fun y : ℝ => (F ((b : ℂ) + y * I) - F s) * Complex.exp (((b : ℂ) + y * I - s) ^ 2) / ((b : ℂ) + y * I - s) := by
    funext y; exact Gne F s _ (fun h => add_mul_I_sub_ne_zero b y s hxb (by rw [h, sub_self]))
  set K : ℝ := Real.exp ((b - a) ^ 2) * (|C| + ‖F s‖) with hK
  have CG : ∀ T : ℝ, (∫ x : ℝ in a..b, GG' F s (x + ((-T : ℝ) : ℂ) * I)) - (∫ x : ℝ in a..b, GG' F s (x + (T : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..T, GG' F s ((b : ℂ) + y * I)) - I • (∫ y : ℝ in (-T)..T, GG' F s ((a : ℂ) + y * I)) = 0 := by
    intro T
    refine integral_boundary_rect_eq_zero_of_differentiableOn (GG' F s) ⟨a, -T⟩ ⟨b, T⟩ ((Gd F a b hF s hs1 hs2).mono ?_)
    intro w hw
    have h1 : w.re ∈ Set.uIcc a b := hw.1
    rw [uIcc_of_le hab.le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hor : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, GG' F s (x + ((σ * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro σ hσ
    have hlim : Tendsto (fun T : ℝ => K * Real.exp (-T) * |b - a|) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K).mul_const |b - a|
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (2 * |s.im| + |c| + 2)] with T hT
    have hT0 : 0 ≤ T := le_trans (by positivity) hT
    have hab' : |σ * T| = T := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hT0]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab.le] at hx
    have := hbd F a b C c hb s hs1 hs2 x (σ * T) hx.1.le hx.2 (by rw [hab']; exact hT)
    rwa [hab'] at this
  have hm := hor (-1) (by simp)
  have hp := hor 1 (by simp)
  have vb := intervalIntegral_tendsto_integral (μ := volume) (f := fun y : ℝ => GG' F s ((b : ℂ) + y * I)) (by rw [gbb]; exact ib1) tendsto_neg_atTop_atBot tendsto_id
  have va := intervalIntegral_tendsto_integral (μ := volume) (f := fun y : ℝ => GG' F s ((a : ℂ) + y * I)) (by rw [ga]; exact ia1) tendsto_neg_atTop_atBot tendsto_id
  have lim := ((hm.sub hp).add (vb.const_smul I)).sub (va.const_smul I)
  have hz : (fun T : ℝ => (∫ x : ℝ in a..b, GG' F s (x + ((-1 * T : ℝ) : ℂ) * I)) - (∫ x : ℝ in a..b, GG' F s (x + ((1 * T : ℝ) : ℂ) * I)) +
      I • (∫ y : ℝ in (-T)..(id T), GG' F s ((b : ℂ) + y * I)) - I • (∫ y : ℝ in (-T)..(id T), GG' F s ((a : ℂ) + y * I))) = fun _ => 0 := by
    funext T
    have := CG T
    simp only [neg_mul, one_mul, id]
    exact this
  rw [hz] at lim
  have h0 := tendsto_nhds_unique tendsto_const_nhds lim
  have hJ : ∫ y : ℝ, GG' F s ((b : ℂ) + y * I) = ∫ y : ℝ, GG' F s ((a : ℂ) + y * I) := by
    have : I • ((∫ y : ℝ, GG' F s ((b : ℂ) + y * I)) - ∫ y : ℝ, GG' F s ((a : ℂ) + y * I)) = 0 := by
      rw [smul_sub]; simpa using h0.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left Complex.I_ne_zero)
  have spl : ∀ x : ℝ, Integrable (fun y : ℝ => (F ((x : ℂ) + y * I) - F s) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)) →
      Integrable (fun y : ℝ => Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)) →
      ∫ y : ℝ, F ((x : ℂ) + y * I) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s) =
        (∫ y : ℝ, (F ((x : ℂ) + y * I) - F s) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)) + F s * ∫ y : ℝ, Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s) := by
    intro x i1 i2
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    congr 1; funext y; ring
  rw [spl b ib1 ib2, spl a ia1 ia2, integral_gaussianCauchy_shift s b, integral_gaussianCauchy_shift s a, phi_pos _ (by linarith), phi_neg _ (by linarith), ← gbb, ← ga, hJ]
  ring

end GeneralLinearForms.Proofs₂.CauchyIntegralFormula
