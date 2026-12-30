import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Vanishing

open Filter Complex MeasureTheory Metric
open scoped Classical ENNReal Topology Nat

namespace GeneralLinearForms.Proofs₂.UnitarityLaplaceTransform
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.OrderOfZeroVanishing

variable {X : Type} [MeasurableSpace X]

theorem exp_le (x₁ x x₂ u : ℝ) (h1 : x₁ ≤ x) (h2 : x ≤ x₂) : Real.exp (x * u) ≤ Real.exp (x₁ * u) + Real.exp (x₂ * u) := by
  rcases le_total 0 u with hu | hu
  · have : Real.exp (x * u) ≤ Real.exp (x₂ * u) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 hu)
    linarith [Real.exp_pos (x₁ * u)]
  · have : Real.exp (x * u) ≤ Real.exp (x₁ * u) := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right h1 hu)
    linarith [Real.exp_pos (x₂ * u)]

theorem mf (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (x : ℝ) : Measurable fun p => F p * Real.exp (x * l p) :=
  hF.mul (Real.measurable_exp.comp (measurable_const.mul hl))

theorem interp (l₀ : Measure X) (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (h0 : ∀ p, 0 ≤ F p) (x₁ x x₂ : ℝ) (h1 : x₁ ≤ x) (h2 : x ≤ x₂)
    (i1 : Integrable (fun p => F p * Real.exp (x₁ * l p)) l₀) (i2 : Integrable (fun p => F p * Real.exp (x₂ * l p)) l₀) : Integrable (fun p => F p * Real.exp (x * l p)) l₀ := by
  refine (i1.add i2).mono' (mf F l hF hl x).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 p) (Real.exp_pos _).le)]
  show _ ≤ F p * Real.exp (x₁ * l p) + F p * Real.exp (x₂ * l p)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le x₁ x x₂ (l p) h1 h2) (h0 p)

theorem iteratedDeriv_cexp_mul_const (a : ℂ) (j : ℕ) : iteratedDeriv j (fun s : ℂ => cexp (s * a)) = fun s => a ^ j * cexp (s * a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have h1 : HasDerivAt (fun s : ℂ => cexp (s * a)) (cexp (s * a) * a) s := by
      have := ((hasDerivAt_id s).mul_const a).cexp
      simpa using this
    rw [(h1.const_mul (a ^ j)).deriv, pow_succ]; ring

theorem hv (l₀ : Measure X) (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (h0 : ∀ p, 0 ≤ F p) (c r : ℝ) (hr : 0 < r)
    (i1 : Integrable (fun p => F p * Real.exp ((c - r) * l p)) l₀) (i2 : Integrable (fun p => F p * Real.exp ((c + r) * l p)) l₀) :
    IsDominatedKernelFamily l₀ (fun p => (F p : ℂ)) (c : ℂ) r (fun p s => cexp (s * (l p : ℂ))) fun p => Real.exp ((c - r) * l p) + Real.exp ((c + r) * l p) := by
  refine ⟨hr, fun p => by fun_prop, ?_, fun p s hs => ?_, ?_⟩
  · exact Complex.measurable_exp.comp (measurable_snd.mul (Complex.measurable_ofReal.comp (hl.comp measurable_fst)))
  · rw [Complex.norm_exp]
    have e : (s * (l p : ℂ)).re = s.re * l p := by simp
    rw [e]
    have h1 := Complex.abs_re_le_norm (s - c)
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := abs_le.1 (le_trans h1 hs)
    exact exp_le _ _ _ _ (by linarith [h2.1]) (by linarith [h2.2])
  · have : (fun p => ‖(F p : ℂ)‖ * (Real.exp ((c - r) * l p) + Real.exp ((c + r) * l p))) = fun p => F p * Real.exp ((c - r) * l p) + F p * Real.exp ((c + r) * l p) := by
      funext p; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 p)]; ring
    rw [this]; exact i1.add i2

noncomputable def LaplaceTransform (l₀ : Measure X) (F l : X → ℝ) (s : ℂ) : ℂ := ∫ p, (F p : ℂ) * cexp (s * (l p : ℂ)) ∂l₀

theorem analyticAt_laplaceTransform (l₀ : Measure X) (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (h0 : ∀ p, 0 ≤ F p) (c r : ℝ) (hr : 0 < r)
    (i1 : Integrable (fun p => F p * Real.exp ((c - r) * l p)) l₀) (i2 : Integrable (fun p => F p * Real.exp ((c + r) * l p)) l₀) : AnalyticAt ℂ (LaplaceTransform l₀ F l) c := by
  have h := hv l₀ F l hF hl h0 c r hr i1 i2
  have : DifferentiableOn ℂ (LaplaceTransform l₀ F l) (ball (c : ℂ) (r / 2)) := fun s hs =>
    (hd (w := fun p => (F p : ℂ)) (Complex.measurable_ofReal.comp hF) h s hs).differentiableAt.differentiableWithinAt
  exact this.analyticAt (ball_mem_nhds _ (half_pos hr))

theorem laplaceIntegral_ofReal (l₀ : Measure X) (F l : X → ℝ) (x : ℝ) : LaplaceTransform l₀ F l x = ((∫ p, F p * Real.exp (x * l p) ∂l₀ : ℝ) : ℂ) := by
  unfold LaplaceTransform
  refine Eq.trans ?_ (integral_ofReal (f := fun p => F p * Real.exp (x * l p)))
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp [Complex.ofReal_exp]

theorem iteratedDeriv_laplaceTransform_eq (l₀ : Measure X) (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (h0 : ∀ p, 0 ≤ F p) (c r : ℝ) (hr : 0 < r)
    (i1 : Integrable (fun p => F p * Real.exp ((c - r) * l p)) l₀) (i2 : Integrable (fun p => F p * Real.exp ((c + r) * l p)) l₀) (j : ℕ) :
    iteratedDeriv j (LaplaceTransform l₀ F l) c = ((∫ p, F p * (l p ^ j * Real.exp (c * l p)) ∂l₀ : ℝ) : ℂ) := by
  have hm : Measurable fun p => (F p : ℂ) := Complex.measurable_ofReal.comp hF
  have := iteratedDeriv_integral_weight_mul hm j r _ _ (hv l₀ F l hF hl h0 c r hr i1 i2)
  unfold LaplaceTransform
  rw [this]
  refine Eq.trans ?_ (integral_ofReal (f := fun p => F p * (l p ^ j * Real.exp (c * l p))))
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [iteratedDeriv_cexp_mul_const]; simp [Complex.ofReal_exp]

section
variable (l₀ : Measure X) (F l : X → ℝ) (hF : Measurable F) (hl : Measurable l) (h0 : ∀ p, 0 ≤ F p) (g : ℂ → ℂ) (σ σ₀ : ℝ)
  (hg : ∀ x : ℝ, σ < x → AnalyticAt ℂ g x) (heq : ∀ x : ℝ, σ₀ < x → g x = LaplaceTransform l₀ F l x)
  (a : ℝ) (ha : σ ≤ a) (hI : ∀ x : ℝ, a < x → Integrable (fun p => F p * Real.exp (x * l p)) l₀)
include hF hl h0 hI

theorem analyticAt_laplaceIntegral_ofReal (x : ℝ) (hx : a < x) : AnalyticAt ℂ (LaplaceTransform l₀ F l) x :=
  analyticAt_laplaceTransform l₀ F l hF hl h0 x ((x - a) / 2) (by linarith) (hI _ (by linarith)) (hI _ (by linarith))

include hg heq ha
theorem eq_laplaceIntegral_ofReal (x : ℝ) (hx : a < x) : g x = LaplaceTransform l₀ F l x := by
  have an : AnalyticOnNhd ℝ (fun y : ℝ => g y - LaplaceTransform l₀ F l y) (Set.Ioi a) := by
    intro y hy
    have hy' : a < y := hy
    have a1 : AnalyticAt ℝ (fun y : ℝ => g y) y := ((hg y (lt_of_le_of_lt ha hy')).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt y)
    have a2 : AnalyticAt ℝ (fun y : ℝ => LaplaceTransform l₀ F l y) y := ((analyticAt_laplaceIntegral_ofReal l₀ F l hF hl h0 a hI y hy').restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt y)
    exact a1.sub a2
  have hz := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi (z₀ := max a σ₀ + 1) (by
      show a < max a σ₀ + 1
      linarith [le_max_left a σ₀]) (by
      filter_upwards [Ioi_mem_nhds (show max a σ₀ < max a σ₀ + 1 by linarith)] with y hy
      have : σ₀ < y := lt_of_le_of_lt (le_max_right a σ₀) hy
      show g y - LaplaceTransform l₀ F l y = 0
      rw [heq y this, sub_self])
  exact sub_eq_zero.1 (hz hx)

theorem eventuallyEq_laplaceIntegral (x : ℝ) (hx : a < x) : g =ᶠ[𝓝 (x : ℂ)] LaplaceTransform l₀ F l := by
  refine (AnalyticAt.frequently_eq_iff_eventually_eq (hg x (lt_of_le_of_lt ha hx)) (analyticAt_laplaceIntegral_ofReal l₀ F l hF hl h0 a hI x hx)).1 ?_
  have hu : Tendsto (fun n : ℕ => ((x + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact (Complex.continuous_ofReal.tendsto x).comp h1
    · intro e
      have e' : x + 1 / ((n : ℝ) + 1) = x := Complex.ofReal_inj.1 (Set.mem_singleton_iff.1 e)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine hu.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact eq_laplaceIntegral_ofReal l₀ F l hF hl h0 g σ σ₀ hg heq a ha hI _ (by linarith)

theorem step (ha' : σ < a) : ∃ δ : ℝ, 0 < δ ∧ σ < a - δ ∧ Integrable (fun p => F p * Real.exp ((a - δ) * l p)) l₀ := by
  obtain ⟨ρ, hρ, han⟩ := (hg a ha').exists_ball_analyticOnNhd
  set ρ' : ℝ := min ρ (a - σ) with hρ'
  have pρ : 0 < ρ' := lt_min hρ (by linarith)
  have lρ : ρ' ≤ ρ := min_le_left _ _
  have lσ : ρ' ≤ a - σ := min_le_right _ _
  set x₀ : ℝ := a + ρ' / 4 with hx₀
  set t : ℝ := ρ' / 2 with ht
  set r : ℝ := ρ' / 8 with hr
  have hxa : a < x₀ := by linarith
  have i1 := hI (x₀ - r) (by rw [hx₀, hr]; linarith)
  have i2 := hI (x₀ + r) (by rw [hx₀, hr]; linarith)
  have dre : ∀ u v : ℝ, dist (u : ℂ) (v : ℂ) = |u - v| := fun u v => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : DifferentiableOn ℂ g (ball (x₀ : ℂ) (3 * ρ' / 4)) := by
    intro z hz
    refine (han z ?_).differentiableAt.differentiableWithinAt
    rw [mem_ball] at hz ⊢
    have h1 : dist (x₀ : ℂ) (a : ℂ) = ρ' / 4 := by rw [dre, hx₀, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith [dist_triangle z (x₀ : ℂ) (a : ℂ)]
  have hz : ((x₀ - t : ℝ) : ℂ) ∈ ball (x₀ : ℂ) (3 * ρ' / 4) := by
    rw [mem_ball, dre, sub_sub_cancel_left, abs_neg, abs_of_pos (by rw [ht]; linarith), ht]; linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hdiff hz
  let fk : ℕ → X → ℝ := fun k p => F p * Real.exp (x₀ * l p) * ((t * l p) ^ (2 * k) / (2 * k)!)
  have fk0 : ∀ k p, 0 ≤ fk k p := fun k p => mul_nonneg (mul_nonneg (h0 p) (Real.exp_pos _).le) (div_nonneg (by rw [pow_mul]; positivity) (by positivity))
  have fkm : ∀ k, Measurable (fk k) := fun k => (mf F l hF hl x₀).mul (((measurable_const.mul hl).pow_const _).div_const _)
  have pr : 0 < r := by rw [hr]; linarith
  have fki : ∀ k, Integrable (fk k) l₀ := by
    intro k
    refine ((i1.add i2).const_mul ((t / r) ^ (2 * k))).mono' (fkm k).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (fk0 k p)]
    have e1 : (t * l p) ^ (2 * k) / (2 * k)! = (t / r) ^ (2 * k) * ((r * |l p|) ^ (2 * k) / (2 * k)!) := by
      have e0 : (t * l p) ^ (2 * k) = ((t / r) * (r * |l p|)) ^ (2 * k) := by
        rw [← mul_assoc, div_mul_cancel₀ _ pr.ne', pow_mul, pow_mul (t * |l p|), mul_pow t (l p) 2, mul_pow t |l p| 2, sq_abs]
      rw [e0, mul_pow (t / r)]; ring
    have e2 : (r * |l p|) ^ (2 * k) / (2 * k)! ≤ Real.exp (r * |l p|) := Real.pow_div_factorial_le_exp _ (by positivity) _
    have e3 : Real.exp (x₀ * l p) * Real.exp (r * |l p|) ≤ Real.exp ((x₀ - r) * l p) + Real.exp ((x₀ + r) * l p) := by
      rw [← Real.exp_add]
      rcases le_total 0 (l p) with h | h
      · rw [abs_of_nonneg h, show x₀ * l p + r * l p = (x₀ + r) * l p by ring]; linarith [Real.exp_pos ((x₀ - r) * l p)]
      · rw [abs_of_nonpos h, show x₀ * l p + r * -l p = (x₀ - r) * l p by ring]; linarith [Real.exp_pos ((x₀ + r) * l p)]
    show F p * Real.exp (x₀ * l p) * ((t * l p) ^ (2 * k) / (2 * k)!) ≤ (t / r) ^ (2 * k) * (F p * Real.exp ((x₀ - r) * l p) + F p * Real.exp ((x₀ + r) * l p))
    rw [e1]
    have p1 : 0 ≤ (t / r) ^ (2 * k) := by rw [pow_mul]; positivity
    calc F p * Real.exp (x₀ * l p) * ((t / r) ^ (2 * k) * ((r * |l p|) ^ (2 * k) / (2 * k)!))
        ≤ F p * Real.exp (x₀ * l p) * ((t / r) ^ (2 * k) * Real.exp (r * |l p|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 p1) (mul_nonneg (h0 p) (Real.exp_pos _).le)
      _ = (t / r) ^ (2 * k) * (F p * (Real.exp (x₀ * l p) * Real.exp (r * |l p|))) := by ring
      _ ≤ (t / r) ^ (2 * k) * (F p * (Real.exp ((x₀ - r) * l p) + Real.exp ((x₀ + r) * l p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (h0 p)) p1
      _ = _ := by ring
  have hterm : ∀ k : ℕ, ‖(((2 * k)! : ℕ) : ℂ)⁻¹ • (((x₀ - t : ℝ) : ℂ) - x₀) ^ (2 * k) • iteratedDeriv (2 * k) g x₀‖ = ∫ p, fk k p ∂l₀ := by
    intro k
    rw [(eventuallyEq_laplaceIntegral l₀ F l hF hl h0 g σ σ₀ hg heq a ha hI x₀ hxa).iteratedDeriv_eq (2 * k), iteratedDeriv_laplaceTransform_eq l₀ F l hF hl h0 x₀ r pr i1 i2 (2 * k)]
    have e : (((2 * k)! : ℕ) : ℂ)⁻¹ • (((x₀ - t : ℝ) : ℂ) - x₀) ^ (2 * k) • ((∫ p, F p * (l p ^ (2 * k) * Real.exp (x₀ * l p)) ∂l₀ : ℝ) : ℂ) = ((∫ p, fk k p ∂l₀ : ℝ) : ℂ) := by
      have : ∫ p, fk k p ∂l₀ = (t ^ (2 * k) / (2 * k)!) * ∫ p, F p * (l p ^ (2 * k) * Real.exp (x₀ * l p)) ∂l₀ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        show F p * Real.exp (x₀ * l p) * ((t * l p) ^ (2 * k) / (2 * k)!) = _
        rw [mul_pow]; ring
      rw [this, smul_eq_mul, smul_eq_mul]
      have e5 : (((x₀ - t : ℝ) : ℂ) - x₀) ^ (2 * k) = ((t ^ (2 * k) : ℝ) : ℂ) := by
        rw [show (((x₀ - t : ℝ) : ℂ) - x₀) = -(t : ℂ) by push_cast; ring, pow_mul, neg_sq, ← pow_mul]; push_cast; rfl
      rw [e5]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fk0 k))]
  have hsum : Summable fun k => ∫ p, fk k p ∂l₀ := by
    have := hs.summable.norm.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simpa using h)
    refine this.congr fun k => ?_
    exact hterm k
  have hpt : ∀ p, HasSum (fun k => fk k p) (F p * Real.exp (x₀ * l p) * Real.cosh (t * l p)) := fun p => (Real.hasSum_cosh (t * l p)).mul_left _
  have mC : Measurable fun p => F p * Real.exp (x₀ * l p) * Real.cosh (t * l p) := (mf F l hF hl x₀).mul (Real.measurable_cosh.comp (measurable_const.mul hl))
  have nC : ∀ p, 0 ≤ F p * Real.exp (x₀ * l p) * Real.cosh (t * l p) := fun p => mul_nonneg (mul_nonneg (h0 p) (Real.exp_pos _).le) (Real.cosh_pos _).le
  have iC : Integrable (fun p => F p * Real.exp (x₀ * l p) * Real.cosh (t * l p)) l₀ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable mC.aestronglyMeasurable (Eventually.of_forall nC)]
    have e1 : ∀ p, ENNReal.ofReal (F p * Real.exp (x₀ * l p) * Real.cosh (t * l p)) = ∑' k, ENNReal.ofReal (fk k p) := fun p => by
      rw [← (hpt p).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => fk0 k p) (hpt p).summable]
    simp_rw [e1]
    rw [lintegral_tsum fun k => (fkm k).ennreal_ofReal.aemeasurable]
    have e2 : ∀ k, ∫⁻ p, ENNReal.ofReal (fk k p) ∂l₀ = ENNReal.ofReal (∫ p, fk k p ∂l₀) := fun k =>
      (ofReal_integral_eq_lintegral_ofReal (fki k) (Eventually.of_forall (fk0 k))).symm
    simp_rw [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (fk0 k)) hsum]
    exact ENNReal.ofReal_ne_top
  refine ⟨ρ' / 4, by linarith, by linarith, ?_⟩
  have ex : a - ρ' / 4 = x₀ - t := by rw [hx₀, ht]; ring
  rw [ex]
  refine (iC.const_mul 2).mono' (mf F l hF hl (x₀ - t)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 p) (Real.exp_pos _).le), Real.cosh_eq, show (x₀ - t) * l p = x₀ * l p + -(t * l p) by ring, Real.exp_add]
  have q1 := Real.exp_pos (t * l p)
  have q2 : 0 ≤ F p * Real.exp (x₀ * l p) := mul_nonneg (h0 p) (Real.exp_pos _).le
  nlinarith [mul_nonneg q2 q1.le]
end

theorem main : LandauLemmaForIntegrals := by
  intro X _ l₀ F l g σ σ₀ hF hl h0 hg hyp
  have heq : ∀ x : ℝ, σ₀ < x → g x = LaplaceTransform l₀ F l x := fun x hx => by rw [laplaceIntegral_ofReal, (hyp x hx).2]
  let A : Set ℝ := {x | σ ≤ x ∧ ∀ y : ℝ, x < y → Integrable (fun p => F p * Real.exp (y * l p)) l₀}
  have hne : A.Nonempty := ⟨max σ σ₀, le_max_left _ _, fun y hy => (hyp y (lt_of_le_of_lt (le_max_right _ _) hy)).1⟩
  have hbd : BddBelow A := ⟨σ, fun x hx => hx.1⟩
  set a := sInf A with ha
  have haσ : σ ≤ a := le_csInf hne fun x hx => hx.1
  have hIa : ∀ y : ℝ, a < y → Integrable (fun p => F p * Real.exp (y * l p)) l₀ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy
    exact hx.2 y hxy
  have : a = σ := by
    by_contra hne'
    have hlt : σ < a := lt_of_le_of_ne haσ (Ne.symm hne')
    obtain ⟨δ, hδ, h1, h2⟩ := step l₀ F l hF hl h0 g σ σ₀ hg heq a haσ hIa hlt
    have : a - δ ∈ A := ⟨h1.le, fun y hy => interp l₀ F l hF hl h0 (a - δ) y (max y (a + 1)) hy.le (le_max_left _ _) h2
      (hIa _ (lt_of_lt_of_le (by linarith) (le_max_right _ _)))⟩
    have := csInf_le hbd this
    linarith
  intro x hx
  exact hIa x (by rw [this]; exact hx)

end GeneralLinearForms.Proofs₂.UnitarityLaplaceTransform
