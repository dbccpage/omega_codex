import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section
namespace GeneralLinearForms.Steinberg.SupA
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Topology Grand.Cusp
open MeasureTheory hiding integral
open RamanujanBound.Change hiding act
open Filter hiding ker
open Grand.Edge (Mat power)
open Grand.Jacquet (RealMat realMat cellTest)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

section
open Complex Set VerticalLineIntegral
variable {η : ℝ → ℂ}

theorem vint' {F : ℂ → ℂ} {σ C : ℝ} (hF : ∀ s : ℂ, s.re = σ → DifferentiableAt ℂ F s) (hb : ∀ s : ℂ, s.re = σ → ‖F s‖ ≤ C * (1 + s.im ^ 2)⁻¹) :
    Integrable fun y : ℝ => F (σ + y * I) :=
  (integrable_inv_one_add_sq.const_mul C).mono' (continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + y * I) (hF _ (by simp)).continuousAt (by fun_prop)).aestronglyMeasurable
    (.of_forall fun y => by simpa using hb (σ + y * I) (by simp))

theorem shift' {F : ℂ → ℂ} {a b C : ℝ} (hF : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ F s) (hab : a ≤ b)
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
      fun s hs => by
        have : s.re ∈ Icc a b := by simpa [uIcc_of_le hab] using (mem_reProdIm.1 hs).1
        exact (hF s this.1 this.2).differentiableWithinAt
    simpa using this
  have h3 := intervalIntegral_tendsto_integral (vint' (σ := b) (fun s h => hF s (h ▸ hab) h.le) fun s h => hb s (h ▸ hab) h.le)
    tendsto_neg_atTop_atBot tendsto_id
  have h4 := intervalIntegral_tendsto_integral (vint' (σ := a) (fun s h => hF s h.ge (h ▸ hab)) fun s h => hb s h.ge (h ▸ hab))
    tendsto_neg_atTop_atBot tendsto_id
  have h5 := (((hor (-1) (by norm_num)).sub (hor 1 (by norm_num))).add (h3.const_smul I)).sub (h4.const_smul I)
  have h6 : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 (0 - 0 + I • (∫ y : ℝ, F (b + y * I)) - I • ∫ y : ℝ, F (a + y * I))) :=
    h5.congr fun T => by simpa using hr T
  have h7 := tendsto_nhds_unique h6 tendsto_const_nhds
  have h8 : I * ((∫ y : ℝ, F (b + y * I)) - ∫ y : ℝ, F (a + y * I)) = 0 := by
    rw [← h7]; simp only [smul_eq_mul]; ring
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left I_ne_zero)).symm

theorem main' (hc : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {l : X → ℝ} (hl : Measurable l) {u : X → ℂ} {a b d M M' : ℝ} (hab : a ≤ b) (hu : Integrable (fun y => exp (-((b + d : ℝ) : ℂ) * l y) * u y) μ)
    {J : ℂ → ℂ} (hJ : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ J s ∧ ‖J s‖ ≤ M')
    (hb : ∀ s : ℂ, s.re = b → J s = ∫ y, exp (-(s + d) * l y) * u y ∂μ)
    (ha : ∀ s : ℂ, s.re = a → ‖J s‖ ≤ M) (x : ℝ) :
    ‖∫ y, η (l y - x) * u y ∂μ‖ ≤ M * Real.exp ((a + d) * x) * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖lap η ((a + d : ℝ) + t * I)‖) := by
  set F : ℂ → ℂ := fun s => J s * (lap η (s + d) * exp ((s + d) * x)) with hF
  have hld := lap_diff hc.continuous hs
  have hFd (s : ℂ) (h1 : a ≤ s.re) (h2 : s.re ≤ b) : DifferentiableAt ℂ F s :=
    (hJ s h1 h2).1.mul (((hld.comp (differentiable_id.add_const _)).mul (by fun_prop)) s)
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
  have e2 := shift' hFd hab (C := M' * C * Real.exp ((|a| + |b| + |d|) * |x|)) fun s h1 h2 => by
    have h3 : |(s + d).re| ≤ |a| + |b| + |d| := by
      rw [add_re, ofReal_re]
      exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, neg_abs_le d], by linarith [le_abs_self b, abs_nonneg a, le_abs_self d]⟩
    have h4 := hC _ h3
    rw [add_im, ofReal_im, add_zero] at h4
    have h5 := (hJ s h1 h2).2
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

end

theorem small {v : Place E} {z c s : ℂ} (hz : ‖z‖ ^ 2 < pnorm v) (hc : ‖c‖ ≤ 1) (hs : 7 / 4 < s.re) :
    ‖z * (c * placeNormNegPow v s)‖ ≤ ((pnorm v : ℝ) ^ (5 / 4 : ℝ))⁻¹ ∧ ((pnorm v : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ pnorm v := by exact_mod_cast one_lt_pnorm v
  have h1 : (1 : ℝ) ≤ pnorm v := by linarith
  have h0 : (0 : ℝ) < pnorm v := by linarith
  constructor
  · have : ‖z‖ ≤ (pnorm v : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hz.le
    rw [norm_mul, norm_mul, MatrixEulerProduct.norm_placeNormNegPow_eq_rpow, ← Real.rpow_neg h0.le]
    calc _ ≤ (pnorm v : ℝ) ^ (1 / 2 : ℝ) * (1 * (pnorm v : ℝ) ^ (-s.re)) := by gcongr
      _ ≤ _ := by rw [one_mul, ← Real.rpow_add h0]; exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  · rw [one_div]
    refine inv_anti₀ two_pos (h2.trans ?_)
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (1 : ℝ) ≤ 5 / 4 by norm_num)

theorem log_pol {v : Place E} {c : ℂ} (hc : ‖c‖ ≤ 1) (β : Multiset ℂ) (h : ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v) :
    ∃ L : ℂ → ℂ, ∀ s : ℂ, 7 / 4 < s.re → DifferentiableAt ℂ L s ∧ Complex.exp (L s) = (pol β (c * placeNormNegPow v s))⁻¹ ∧
      ‖L s‖ ≤ β.card * (2 * ((pnorm v : ℝ) ^ (5 / 4 : ℝ))⁻¹) := by
  induction β using Multiset.induction_on with
  | empty => exact ⟨0, fun s _ => ⟨differentiableAt_const _, by simp [pol], by simp⟩⟩
  | cons z β ih =>
    obtain ⟨L, hL⟩ := ih fun w hw => h w (by simp [hw])
    refine ⟨fun s => L s - Complex.log (1 + -(z * (c * placeNormNegPow v s))), fun s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hL s hs
    obtain ⟨h4, h5⟩ := small (h z (by simp)) hc hs
    rw [← norm_neg] at h4
    have h6 := Complex.mem_slitPlane_of_norm_lt_one (h4.trans_lt (h5.trans_lt (by norm_num)))
    refine ⟨h1.sub (.clog ?_ h6), ?_, (norm_sub_le _ _).trans ?_⟩
    · simp only [ZetaIntegralContinuation.placeNormNegPow_eq_exp]; fun_prop
    · rw [Complex.exp_sub, h2, Complex.exp_log (Complex.slitPlane_ne_zero h6)]
      simp only [pol, Multiset.map_cons, Multiset.prod_cons, mul_inv, div_eq_mul_inv, sub_eq_add_neg, mul_comm]
    · have := Complex.norm_log_one_add_half_le_self (h4.trans h5)
      rw [Multiset.card_cons]; push_cast
      linarith [norm_nonneg (-(z * (c * placeNormNegPow v s)))]

variable (E r) in
theorem euler_bd : ∃ C, ∀ (c : Place E → ℂ) (β : Place E → Multiset ℂ), (∀ v, ‖c v‖ ≤ 1) → (∀ v, (β v).card ≤ r ∧ ∀ z ∈ β v, ‖z‖ ^ 2 < pnorm v) →
    ∀ s : ℂ, 7 / 4 < s.re → DifferentiableAt ℂ (eulerTw c β) s ∧ ‖eulerTw c β s‖ ≤ C := by
  have hs := ((Automorphic.summable_pnorm E (σ := 5 / 4) (by norm_num)).mul_left 2).mul_left (r : ℝ)
  refine ⟨Real.exp (∑' v : Place E, r * (2 * ((pnorm v : ℝ) ^ (5 / 4 : ℝ))⁻¹)), fun c β hc hβ s h => ?_⟩
  choose L hL using fun v => log_pol (hc v) (β v) (hβ v).2
  have b (v s) (h : 7 / 4 < s.re) : ‖L v s‖ ≤ r * (2 * ((pnorm v : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (hL v s h).2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hβ v).1) (by positivity))
  have e (s : ℂ) (h : 7 / 4 < s.re) : eulerTw c β s = Complex.exp (∑' v, L v s) := by
    rw [← (Summable.of_norm_bounded hs (b · s h)).hasSum.cexp.tprod_eq]
    exact tprod_congr fun v => (hL v s h).2.1.symm
  have o : IsOpen {s : ℂ | 7 / 4 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨((Complex.differentiableOn_tsum_of_summable_norm hs (fun v s h => (hL v s h).1.differentiableWithinAt) o b).cexp.congr e).differentiableAt
    (o.mem_nhds h), ?_⟩
  rw [e s h]
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (tsum_of_norm_bounded hs.hasSum (b · s h)))

end GeneralLinearForms.Steinberg.SupA
