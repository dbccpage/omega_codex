import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace VerticalLineIntegral
open Complex Set
open scoped FourierTransform

def lap (η : ℝ → ℂ) (w : ℂ) : ℂ := ∫ t, η t * exp (w * t)

variable {η : ℝ → ℂ}

theorem int_c (hc : Continuous η) (hs : HasCompactSupport η) {g : ℝ → ℂ} (hg : Continuous g) : Integrable fun t => η t * g t :=
  (hc.mul hg).integrable_of_hasCompactSupport hs.mul_right

theorem int_r (hc : Continuous η) (hs : HasCompactSupport η) {g : ℝ → ℝ} (hg : Continuous g) : Integrable fun t => ‖η t‖ * g t :=
  (hc.norm.mul hg).integrable_of_hasCompactSupport hs.norm.mul_right

theorem norm_exp_le {w : ℂ} {A : ℝ} (hw : |w.re| ≤ A) (t : ℝ) : ‖exp (w * t)‖ ≤ Real.exp (A * |t|) := by
  rw [norm_exp, Real.exp_le_exp, re_mul_ofReal]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

theorem lap_bd (hc : Continuous η) (hs : HasCompactSupport η) (A : ℝ) : ∃ C, ∀ w : ℂ, |w.re| ≤ A → ‖lap η w‖ ≤ C :=
  ⟨_, fun w hw => norm_integral_le_of_norm_le (int_r hc hs (g := fun t => Real.exp (A * |t|)) (by fun_prop))
    (.of_forall fun t => by rw [norm_mul]; gcongr; exact norm_exp_le hw t)⟩

theorem lap_deriv (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (w : ℂ) : w * lap η w = -lap (deriv η) w := by
  have h1 : Continuous (deriv η) := hc.continuous_deriv (by simp)
  have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := η) (u' := deriv η) (v := fun t : ℝ => exp (w * t))
    (v' := fun t : ℝ => exp (w * t) * w) (fun t _ => (hc.differentiable (by simp) t).hasDerivAt)
    (fun t _ => by simpa using ((hasDerivAt_id t).ofReal_comp.const_mul w).cexp)
    (int_c hc.continuous hs (by fun_prop)) (int_c h1 hs.deriv (by fun_prop)) (int_c hc.continuous hs (by fun_prop))
  rw [lap, lap, ← this, ← integral_const_mul]
  congr 1; ext t; ring

theorem lap_decay (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (A : ℝ) :
    ∃ C, ∀ w : ℂ, |w.re| ≤ A → ‖lap η w‖ ≤ C * (1 + w.im ^ 2)⁻¹ := by
  have h1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.1 hc).2
  obtain ⟨C, hC⟩ := lap_bd hc.continuous hs A
  obtain ⟨C', hC'⟩ := lap_bd (h1.continuous_deriv (by simp)) hs.deriv.deriv A
  refine ⟨C + C', fun w hw => ?_⟩
  have e : ‖w‖ ^ 2 * ‖lap η w‖ = ‖lap (deriv (deriv η)) w‖ := by
    rw [← norm_neg (lap (deriv (deriv η)) w), ← lap_deriv h1 hs.deriv, norm_mul, ← norm_neg (lap (deriv η) w), ← lap_deriv hc hs, norm_mul]; ring
  have h2 : w.im ^ 2 ≤ ‖w‖ ^ 2 := by rw [← sq_abs]; gcongr; exact abs_im_le_norm w
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [hC w hw, hC' w hw, norm_nonneg (lap η w)]

theorem lap_diff (hc : Continuous η) (hs : HasCompactSupport η) : Differentiable ℂ (lap η) := fun w₀ => by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (w : ℂ) (t : ℝ) => η t * exp (w * t))
    (F' := fun (w : ℂ) (t : ℝ) => η t * (exp (w * t) * t)) (bound := fun t => ‖η t‖ * (Real.exp ((‖w₀‖ + 1) * |t|) * |t|))
    (Metric.ball_mem_nhds w₀ one_pos) (.of_forall fun w => (int_c hc hs (by fun_prop)).1) (int_c hc hs (by fun_prop))
    (int_c hc hs (by fun_prop)).1 (.of_forall fun t w hw => ?_) (int_r hc hs (by fun_prop))
    (.of_forall fun t w _ => ?_)).2.differentiableAt
  · rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
    refine norm_exp_le ((abs_re_le_norm w).trans ?_) t
    exact norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  · simpa using (((hasDerivAt_id w).mul_const (t : ℂ)).cexp).const_mul (η t)

theorem integrable_vertical_line {F : ℂ → ℂ} (hF : Continuous F) {σ C : ℝ} (hb : ∀ s : ℂ, s.re = σ → ‖F s‖ ≤ C * (1 + s.im ^ 2)⁻¹) :
    Integrable fun y : ℝ => F (σ + y * I) :=
  (integrable_inv_one_add_sq.const_mul C).mono' (by fun_prop) (.of_forall fun y => by simpa using hb (σ + y * I) (by simp))

theorem integrable_lap_vertical (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (c : ℝ) : Integrable fun y : ℝ => lap η (c + y * I) := by
  obtain ⟨C, hC⟩ := lap_decay hc hs |c|
  exact integrable_vertical_line (lap_diff hc.continuous hs).continuous fun s h => hC s (by rw [h])

theorem lap_inv (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (c u : ℝ) :
    η u = (2 * Real.pi)⁻¹ • ∫ y : ℝ, lap η (c + y * I) * exp (-(c + y * I) * u) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 (v : ℝ) : 𝓕 (fun t : ℝ => η t * exp (c * t)) v = lap η (c + (-(2 * Real.pi) * v : ℝ) * I) := by
    rw [Real.fourier_real_eq_integral_exp_smul, lap]
    congr 1; ext t
    rw [smul_eq_mul, mul_left_comm, ← exp_add]; congr 2; push_cast; ring
  have hi : Integrable (𝓕 fun t : ℝ => η t * exp (c * t)) := by
    rw [funext e1]
    exact (integrable_lap_vertical hc hs c).comp_mul_left' (neg_ne_zero.2 hp.ne')
  have hcont : Continuous fun t : ℝ => η t * exp (c * t) := hc.continuous.mul (by fun_prop)
  have := (int_c hc.continuous hs (g := fun t : ℝ => exp (c * t)) (by fun_prop)).fourierInv_fourier_eq hi (v := u) hcont.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at this
  have e2 := Measure.integral_comp_mul_left (fun y : ℝ => lap η (c + y * I) * exp (-(c + y * I) * u)) (-(2 * Real.pi))
  rw [inv_neg, abs_neg, abs_of_pos (inv_pos.2 hp)] at e2
  rw [← e2, ← mul_left_inj' (exp_ne_zero (c * u)), ← this, ← integral_mul_const]
  congr 1; ext v
  rw [e1, smul_eq_mul, mul_comm, mul_assoc _ (exp _), ← exp_add]; congr 2; push_cast; ring

theorem shift {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b C : ℝ} (hab : a ≤ b)
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * (1 + s.im ^ 2)⁻¹) : ∫ y : ℝ, F (a + y * I) = ∫ y : ℝ, F (b + y * I) := by
  have gz : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  have hor (e : ℝ) (he : e ^ 2 = 1) : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F (x + ((e * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    have hz : Tendsto (fun T : ℝ => C * (1 + T ^ 2)⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa using (gz.const_mul C).mul_const |b - a|
    refine squeeze_zero_norm (fun T => ?_) hz
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab, mem_Ioc] at hx
    have := hb (x + ((e * T : ℝ) : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add, add_zero] at this
    rwa [mul_pow, he, one_mul] at this
  have hr : ∀ T : ℝ, (∫ x : ℝ in a..b, F (x + (((-1) * T : ℝ) : ℂ) * I)) - (∫ x : ℝ in a..b, F (x + ((1 * T : ℝ) : ℂ) * I))
      + I • (∫ y : ℝ in (-T)..T, F (b + y * I)) - I • (∫ y : ℝ in (-T)..T, F (a + y * I)) = 0 := by
    intro T
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (a + ((-T : ℝ) : ℂ) * I) (b + (T : ℂ) * I)
      hF.differentiableOn
    simpa using this
  have h3 := intervalIntegral_tendsto_integral (integrable_vertical_line hF.continuous (σ := b) fun s h => hb s (h ▸ hab) h.le)
    tendsto_neg_atTop_atBot tendsto_id
  have h4 := intervalIntegral_tendsto_integral (integrable_vertical_line hF.continuous (σ := a) fun s h => hb s h.ge (h ▸ hab))
    tendsto_neg_atTop_atBot tendsto_id
  have h5 := (((hor (-1) (by norm_num)).sub (hor 1 (by norm_num))).add (h3.const_smul I)).sub (h4.const_smul I)
  have h6 : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (0 - 0 + I • (∫ y : ℝ, F (b + y * I)) - I • ∫ y : ℝ, F (a + y * I))) :=
    h5.congr fun T => by simpa using hr T
  have h7 := tendsto_nhds_unique h6 tendsto_const_nhds
  have h8 : I * ((∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I)) = 0 := by
    rw [← h7]; simp only [smul_eq_mul]; ring
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left I_ne_zero)).symm

theorem pw (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (N : ℕ) : x ^ N ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (c * x) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hc.le hx) N
  have hf : (0 : ℝ) < N.factorial := by positivity
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc x ^ N * c ^ N = c ^ N * x ^ N := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem strip {J : ℂ → ℂ} (hJ : FinOrder J) {a b C : ℝ} (hab : a < b) (ha : ∀ s : ℂ, s.re = a → ‖J s‖ ≤ C)
    (hb : ∀ s : ℂ, s.re = b → ‖J s‖ ≤ C) (z : ℂ) (h1 : a ≤ z.re) (h2 : z.re ≤ b) : ‖J z‖ ≤ C := by
  set A := |a| + |b| with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K, ρ, hK⟩ := hJ.2 A
  obtain ⟨N, hN⟩ := exists_nat_ge ρ
  obtain ⟨c, hc, hc'⟩ := exists_between (div_pos Real.pi_pos (sub_pos.2 hab))
  refine PhragmenLindelof.vertical_strip (a := a) (b := b) hJ.1.diffContOnCl
    ⟨c, hc', ((N.factorial : ℝ) / c ^ N) * Real.exp (c * (1 + A)), ?_⟩ ha hb h1 h2
  refine Asymptotics.IsBigO.of_bound |K| (Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun w hw => ?_))
  have hw' : |w.re| ≤ A := abs_le.2 ⟨by linarith [hw.1, neg_abs_le a, abs_nonneg b], by linarith [hw.2, le_abs_self b, abs_nonneg a]⟩
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine (hK w hw').trans ?_
  refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
  have h0 := norm_nonneg w
  have h1 : 1 ≤ 1 + ‖w‖ := by linarith
  have h2 : ‖w‖ ≤ A + |w.im| := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
  calc (1 + ‖w‖) ^ ρ ≤ (1 + ‖w‖) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hN
    _ = (1 + ‖w‖) ^ N := Real.rpow_natCast _ _
    _ ≤ (1 + A + |w.im|) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
    _ ≤ ((N.factorial : ℝ) / c ^ N) * Real.exp (c * (1 + A + |w.im|)) := pw c _ hc (by positivity) N
    _ = _ := by rw [mul_add c, Real.exp_add]; ring

theorem main (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {l : X → ℝ} (hl : Measurable l) {u : X → ℂ} {a b d M : ℝ} (hab : a < b) (hu : Integrable (fun y => exp (-((b + d : ℝ) : ℂ) * l y) * u y) μ)
    {J : ℂ → ℂ} (hJ : FinOrder J) (hb : ∀ s : ℂ, s.re = b → J s = ∫ y, exp (-(s + d) * l y) * u y ∂μ)
    (ha : ∀ s : ℂ, s.re = a → ‖J s‖ ≤ M) (x : ℝ) :
    ‖∫ y, η (l y - x) * u y ∂μ‖ ≤ M * Real.exp ((a + d) * x) * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖lap η ((a + d : ℝ) + t * I)‖) := by
  set F : ℂ → ℂ := fun s => J s * (lap η (s + d) * exp ((s + d) * x)) with hF
  have hld := lap_diff hc.continuous hs
  have hFd : Differentiable ℂ F := hJ.1.mul ((hld.comp (differentiable_id.add_const _)).mul (by fun_prop))
  have e1 : ∫ y, η (l y - x) * u y ∂μ = (2 * Real.pi)⁻¹ • ∫ t : ℝ, F (b + t * I) := by
    have hi : Integrable (fun p : X × ℝ => (exp (-((b + d : ℝ) : ℂ) * l p.1) * u p.1) * lap η ((b + d : ℝ) + p.2 * I) *
        exp (((b + d) * x : ℝ) + ((x - l p.1) * p.2 : ℝ) * I)) (μ.prod volume) := by
      refine (hu.mul_prod (integrable_lap_vertical hc hs (b + d))).mul_bdd (c := Real.exp ((b + d) * x)) (Measurable.aestronglyMeasurable ?_)
        (.of_forall fun p => ?_)
      · have : Measurable fun p : X × ℝ => l p.1 := hl.comp measurable_fst
        exact (measurable_const.add ((measurable_ofReal.comp ((measurable_const.sub this).mul measurable_snd)).mul_const _)).cexp
      · rw [exp_add, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal, mul_one]
    have := integral_integral_swap (f := fun y (t : ℝ) => (exp (-((b + d : ℝ) : ℂ) * l y) * u y) * lap η ((b + d : ℝ) + t * I) *
        exp (((b + d) * x : ℝ) + ((x - l y) * t : ℝ) * I)) hi
    simp_rw [lap_inv hc hs (b + d), smul_mul_assoc, integral_smul, ← integral_mul_const]
    congr 1
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; ext y; congr 1; ext t
      have : exp (-(((b + d : ℝ) : ℂ) + t * I) * (l y - x : ℝ)) =
          exp (-((b + d : ℝ) : ℂ) * l y) * exp (((b + d) * x : ℝ) + ((x - l y) * t : ℝ) * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    · congr 1; ext t
      rw [hF]; dsimp only
      rw [hb _ (by simp), ← integral_mul_const]
      congr 1; ext y
      have : exp (-((b : ℂ) + t * I + d) * l y) * exp (((b : ℂ) + t * I + d) * x) =
          exp (-((b + d : ℝ) : ℂ) * l y) * exp (((b + d) * x : ℝ) + ((x - l y) * t : ℝ) * I) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      have e : (((b + d : ℝ) : ℂ) + t * I) = b + t * I + d := by push_cast; ring
      rw [e]
      linear_combination (-(u y * lap η (b + t * I + d))) * this
  obtain ⟨C, hC⟩ := lap_decay hc hs (|a| + |b| + |d|)
  have hJb := strip hJ hab (C := max M (∫ y, ‖exp (-((b + d : ℝ) : ℂ) * l y) * u y‖ ∂μ)) (fun s h => le_max_of_le_left (ha s h))
    fun s h => le_max_of_le_right (by
      rw [hb s h]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext y
      simp [norm_exp, h])
  generalize max M _ = M' at hJb
  have e2 := shift hFd hab.le (C := M' * C * Real.exp ((|a| + |b| + |d|) * |x|)) fun s h1 h2 => by
    have h3 : |(s + d).re| ≤ |a| + |b| + |d| := by
      rw [add_re, ofReal_re]
      exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, neg_abs_le d], by linarith [le_abs_self b, abs_nonneg a, le_abs_self d]⟩
    have h4 := hC _ h3
    rw [add_im, ofReal_im, add_zero] at h4
    have h5 := hJb s h1 h2
    calc ‖F s‖ = ‖J s‖ * (‖lap η (s + d)‖ * ‖exp ((s + d) * x)‖) := by simp only [hF, norm_mul]
      _ ≤ M' * (C * (1 + s.im ^ 2)⁻¹ * Real.exp ((|a| + |b| + |d|) * |x|)) :=
        mul_le_mul h5 (mul_le_mul h4 (norm_exp_le h3 x) (norm_nonneg _) ((norm_nonneg _).trans h4)) (by positivity)
          ((norm_nonneg _).trans h5)
      _ = _ := by ring
  rw [e1, ← e2, norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((integrable_lap_vertical hc hs (a + d)).norm.const_mul _)
    (.of_forall fun t => ?_)) (by positivity)
  have e : (((a + d : ℝ) : ℂ) + t * I) = a + t * I + d := by push_cast; ring
  have e' : ‖exp (((a : ℂ) + t * I + d) * x)‖ = Real.exp ((a + d) * x) := by simp [norm_exp]
  simp only [hF, norm_mul]
  rw [e, e', mul_comm ‖lap η _‖, ← mul_assoc]
  gcongr
  exact ha _ (by simp)

end VerticalLineIntegral

end GeneralLinearForms.Arcs
