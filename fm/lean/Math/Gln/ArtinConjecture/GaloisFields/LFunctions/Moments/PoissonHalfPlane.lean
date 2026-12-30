import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
set_option autoImplicit false
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate Real
noncomputable section
namespace ArtinGaloisProofs.e_moments

def K (z₀ : ℂ) (y : ℝ) : ℝ := ((y - z₀.im) ^ 2 + z₀.re ^ 2)⁻¹

theorem K_eq {z₀ : ℂ} (h₀ : 0 < z₀.re) (y : ℝ) :
    K z₀ y = (z₀.re ^ 2)⁻¹ * (1 + ((y - z₀.im) / z₀.re) ^ 2)⁻¹ := by
  rw [K, ← mul_inv]; congr 1; field_simp; ring

theorem K_int {z₀ : ℂ} (h₀ : 0 < z₀.re) : Integrable (K z₀) := by
  have h : Integrable fun y : ℝ => (1 + (y / z₀.re) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_div h₀.ne'
  rw [funext (K_eq h₀)]
  exact (h.comp_sub_right z₀.im).const_mul _

theorem K_integral {z₀ : ℂ} (h₀ : 0 < z₀.re) : ∫ y, K z₀ y = π / z₀.re := by
  rw [funext (K_eq h₀), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y => (1 + (y / z₀.re) ^ 2)⁻¹) z₀.im,
    Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹), integral_univ_inv_one_add_sq, abs_of_pos h₀, smul_eq_mul]
  field_simp

theorem K_nonneg (z₀ : ℂ) (y : ℝ) : 0 ≤ K z₀ y := by unfold K; positivity

theorem poisson {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ} (hB : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B)
    {z₀ : ℂ} (h₀ : 0 < z₀.re) :
    ∫ y : ℝ, f (y * I) * (K z₀ y : ℂ) = ((π / z₀.re : ℝ) : ℂ) * f z₀ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ h₀.le)
  set φ : ℂ → ℂ := fun z => dslope f z₀ z / (z + conj z₀) with hφ
  have hden : ∀ z : ℂ, 0 ≤ z.re → z + conj z₀ ≠ 0 := fun z hz h => by
    have := congrArg Complex.re h
    simp at this; linarith
  have hd : DifferentiableOn ℂ φ {z | 0 ≤ z.re} := by
    refine DifferentiableOn.div ?_ ((differentiable_id.add_const _).differentiableOn) hden
    exact ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn).mono (Set.subset_univ _)
  have hline : ∀ y : ℝ, φ (y * I) = (f z₀ - f (y * I)) * (K z₀ y : ℂ) := fun y => by
    have hne : (y : ℂ) * I ≠ z₀ := fun h => by
      have := congrArg Complex.re h
      simp at this; linarith
    have e : ((y : ℂ) * I - z₀) * ((y : ℂ) * I + conj z₀) = -(((y - z₀.im) ^ 2 + z₀.re ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [pow_two] <;> ring
    simp only [hφ, dslope_of_ne _ hne, slope_def_field, K, Complex.ofReal_inv]
    rw [div_div, e, div_neg, ← neg_div, neg_sub, div_eq_mul_inv]
  have hint : Integrable fun y : ℝ => f (y * I) * (K z₀ y : ℂ) :=
    (K_int h₀).ofReal.bdd_mul (c := B) (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => hB _ (by simp))
  have hint' : Integrable fun y : ℝ => f z₀ * (K z₀ y : ℂ) := (K_int h₀).ofReal.const_mul _
  have hφi : Integrable fun y : ℝ => φ (y * I) := by
    simp_rw [hline, sub_mul]; exact hint'.sub hint
  have hfar : ∀ R : ℝ, 2 * ‖z₀‖ + 1 ≤ R → ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖φ z‖ ≤ 8 * B / R ^ 2 := by
    intro R hR z hz hzR
    have h1 : R / 2 ≤ ‖z - z₀‖ := by have := norm_sub_norm_le z z₀; linarith [norm_nonneg z₀]
    have h2 : R / 2 ≤ ‖z + conj z₀‖ := by
      have := norm_sub_norm_le z (-conj z₀)
      rw [norm_neg, Complex.norm_conj, sub_neg_eq_add] at this; linarith [norm_nonneg z₀]
    have hR0 : 0 < R := by linarith [norm_nonneg z₀]
    have hne : z ≠ z₀ := fun h => by rw [h, sub_self, norm_zero] at h1; linarith
    simp only [hφ, dslope_of_ne _ hne, slope_def_field, norm_div, div_div, norm_mul]
    calc ‖f z - f z₀‖ / (‖z - z₀‖ * ‖z + conj z₀‖) ≤ (2 * B) / (R / 2 * (R / 2)) := by
          gcongr
          linarith [norm_sub_le (f z) (f z₀), hB z hz, hB z₀ h₀.le]
      _ = 8 * B / R ^ 2 := by field_simp; ring
  have hsmall : ∀ R : ℝ, 2 * ‖z₀‖ + 1 ≤ R → ‖∫ y : ℝ in -R..R, φ (y * I)‖ ≤ 32 * B / R := by
    intro R hR
    have hR0 : 0 < R := by linarith [norm_nonneg z₀]
    have H : DifferentiableOn ℂ φ
        (Set.uIcc (⟨0, -R⟩ : ℂ).re (⟨R, R⟩ : ℂ).re ×ℂ Set.uIcc (⟨0, -R⟩ : ℂ).im (⟨R, R⟩ : ℂ).im) :=
      hd.mono fun z hz => by
        have := hz.1; rw [Set.mem_preimage, Set.uIcc_of_le hR0.le] at this; exact this.1
    have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ ⟨0, -R⟩ ⟨R, R⟩ H
    simp only [smul_eq_mul, Complex.ofReal_zero, zero_add] at e
    have b1 : ∀ s : ℝ, |s| = R → ‖∫ x : ℝ in (0 : ℝ)..R, φ (x + s * I)‖ ≤ 8 * B / R ^ 2 * R := fun s hs => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * B / R ^ 2) fun x hx => ?_).trans
        (by rw [sub_zero, abs_of_pos hR0])
      rw [Set.uIoc_of_le hR0.le] at hx
      refine hfar R hR _ (by simpa using hx.1.le) ?_
      calc R = |((x : ℂ) + s * I).im| := by simp [hs]
        _ ≤ _ := Complex.abs_im_le_norm _
    have b2 : ‖∫ y : ℝ in -R..R, φ ((R : ℂ) + y * I)‖ ≤ 8 * B / R ^ 2 * (2 * R) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * B / R ^ 2) fun y _ => ?_).trans
        (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * R)])
      refine hfar R hR _ (by simp [hR0.le]) ?_
      calc R = |((R : ℂ) + y * I).re| := by simp [abs_of_pos hR0]
        _ ≤ _ := Complex.abs_re_le_norm _
    have b3 := b1 (-R) (by simp [abs_of_pos hR0])
    have b4 := b1 R (abs_of_pos hR0)
    have e' : I * (∫ y : ℝ in -R..R, φ (y * I)) = (∫ x : ℝ in (0 : ℝ)..R, φ (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, φ (x + R * I)) + I * (∫ y : ℝ in -R..R, φ ((R : ℂ) + y * I)) :=
      (sub_eq_zero.1 e).symm
    calc ‖∫ y : ℝ in -R..R, φ (y * I)‖ = ‖I * ∫ y : ℝ in -R..R, φ (y * I)‖ := by simp
      _ ≤ 8 * B / R ^ 2 * R + 8 * B / R ^ 2 * R + 8 * B / R ^ 2 * (2 * R) := by
          rw [e']
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul]
          linarith [norm_sub_le (∫ x : ℝ in (0 : ℝ)..R, φ (x + (-R : ℝ) * I)) (∫ x : ℝ in (0 : ℝ)..R, φ (x + R * I))]
      _ = 32 * B / R := by field_simp; ring
  have h0 : Tendsto (fun R : ℝ => ∫ y : ℝ in -R..R, φ (y * I)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop _).mono hsmall) (tendsto_const_nhds.div_atTop tendsto_id)
  have h1 := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hφi tendsto_neg_atTop_atBot tendsto_id) h0
  simp_rw [hline, sub_mul] at h1
  rw [integral_sub hint' hint, MeasureTheory.integral_const_mul, integral_complex_ofReal, K_integral h₀, sub_eq_zero] at h1
  rw [← h1, mul_comm]

theorem half_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B : ℝ} (hB : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ B)
    {x₀ : ℝ} (hx : 0 < x₀) {z₀ : ℂ} (h₀ : x₀ ≤ z₀.re) :
    ‖f z₀‖ ≤ (1 + ‖z₀‖) * ((∫ y : ℝ, ‖f (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹) + 1 / x₀) := by
  have hx0 : 0 < z₀.re := hx.trans_le h₀
  set J : ℝ := ∫ y : ℝ, ‖f (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹ with hJ
  set s : ℝ := 1 + ‖z₀‖ with hs
  have hs0 : 0 < s := by positivity
  set c : ℝ := 1 + 2 * z₀.im ^ 2 + 2 * z₀.re ^ 2 with hc
  have hc2 : c ≤ 2 * s ^ 2 := by
    have := Complex.sq_norm z₀
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z₀]
  have hJi : Integrable fun y : ℝ => ‖f (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹ := by
    refine integrable_inv_one_add_sq.bdd_mul (c := B ^ 2)
      (((hf.continuous.comp (by fun_prop)).norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [norm_pow, norm_norm, Function.comp_apply, Pi.pow_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB _ (by simp)) 2
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  have key : π * ‖f z₀‖ ≤ ∫ y : ℝ, (s / 2 * (‖f (y * I)‖ ^ 2 * (1 + y ^ 2)⁻¹) + c / (2 * s) * K z₀ y) := by
    have e : ‖((π / z₀.re : ℝ) : ℂ) * f z₀‖ = π / z₀.re * ‖f z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc π * ‖f z₀‖ = z₀.re * ‖∫ y : ℝ, f (y * I) * (K z₀ y : ℂ)‖ := by
          rw [poisson hf hB hx0, e]; field_simp
      _ ≤ z₀.re * ∫ y : ℝ, ‖f (y * I) * (K z₀ y : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hx0.le
      _ = ∫ y : ℝ, z₀.re * ‖f (y * I) * (K z₀ y : ℂ)‖ := (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ _ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
            ((hJi.const_mul _).add ((K_int hx0).const_mul _)) (Eventually.of_forall fun y => ?_)
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K_nonneg z₀ y), Pi.add_apply]
          have hd : 0 < (y - z₀.im) ^ 2 + z₀.re ^ 2 := by positivity
          have k1 : z₀.re ^ 2 * K z₀ y ≤ 1 := by
            rw [K, mul_inv_le_iff₀ hd]; nlinarith
          have k2 : (y - z₀.im) ^ 2 * K z₀ y ≤ 1 := by
            rw [K, mul_inv_le_iff₀ hd]; nlinarith
          have k3 : z₀.re ^ 2 * K z₀ y ^ 2 * (1 + y ^ 2) ≤ c * K z₀ y := by
            have hk := K_nonneg z₀ y
            have : 1 + y ^ 2 ≤ (1 + 2 * z₀.im ^ 2) + 2 * (y - z₀.im) ^ 2 := by nlinarith [sq_nonneg (y - 2 * z₀.im)]
            calc z₀.re ^ 2 * K z₀ y ^ 2 * (1 + y ^ 2)
                ≤ z₀.re ^ 2 * K z₀ y ^ 2 * ((1 + 2 * z₀.im ^ 2) + 2 * (y - z₀.im) ^ 2) := by gcongr
              _ = (z₀.re ^ 2 * K z₀ y) * ((1 + 2 * z₀.im ^ 2) * K z₀ y) +
                  2 * z₀.re ^ 2 * K z₀ y * ((y - z₀.im) ^ 2 * K z₀ y) := by ring
              _ ≤ 1 * ((1 + 2 * z₀.im ^ 2) * K z₀ y) + 2 * z₀.re ^ 2 * K z₀ y * 1 := by gcongr
              _ = c * K z₀ y := by rw [hc]; ring
          set a : ℝ := ‖f (y * I)‖
          have amgm : z₀.re * (a * K z₀ y) ≤
              s / 2 * (a ^ 2 * (1 + y ^ 2)⁻¹) + z₀.re ^ 2 * K z₀ y ^ 2 * (1 + y ^ 2) / (2 * s) := by
            have : 0 ≤ (s * a - z₀.re * K z₀ y * (1 + y ^ 2)) ^ 2 / (2 * s * (1 + y ^ 2)) := by positivity
            refine le_of_sub_nonneg (this.trans_eq ?_)
            field_simp; ring
          refine amgm.trans (add_le_add le_rfl ?_)
          rw [div_mul_eq_mul_div]; gcongr
  rw [integral_add (hJi.const_mul _) ((K_int hx0).const_mul _), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, K_integral hx0] at key
  have h3 : c / (2 * s) * (π / z₀.re) ≤ s * (π / x₀) :=
    mul_le_mul ((div_le_iff₀ (by positivity)).2 (by nlinarith)) (by gcongr) (by positivity) hs0.le
  have h4 : s / 2 * J ≤ π * (s * J) := by nlinarith [Real.two_le_pi, mul_nonneg hs0.le hJ0]
  refine le_of_mul_le_mul_left ?_ Real.pi_pos
  calc π * ‖f z₀‖ ≤ s / 2 * J + c / (2 * s) * (π / z₀.re) := key
    _ ≤ π * (s * J) + s * (π / x₀) := add_le_add h4 h3
    _ = π * (s * (J + 1 / x₀)) := by ring

end ArtinGaloisProofs.e_moments
