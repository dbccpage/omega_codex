import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LaplaceTransformBound
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Filter Topology Complex MeasureTheory Set
open scoped ContDiff

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Mellin
open GeneralLinearForms.Arcs (FinOrder)
open GeneralLinearForms.Arcs.VerticalLineIntegral

structure Small (η : ℝ → ℂ) : Prop where
  sm : ContDiff ℝ ∞ η
  cs : HasCompactSupport η
  supp : ∀ t, η t ≠ 0 → |t| ≤ 1
  mass : ∫ t, ‖η t‖ ≤ 1

variable {η : ℝ → ℂ} {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {l : X → ℝ}

theorem lap_le (h : Small η) (w : ℂ) : ‖lap η w‖ ≤ Real.exp |w.re| := by
  refine (norm_integral_le_of_norm_le (int_r h.sm.continuous h.cs (g := fun _ => Real.exp |w.re|) continuous_const)
    (.of_forall fun t => ?_)).trans ?_
  · by_cases e : η t = 0
    · simp [e]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_exp_le le_rfl t).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
    exact mul_le_of_le_one_right (abs_nonneg _) (h.supp t e)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h.mass

theorem line (h : Small η) (hl : Measurable l) {u : X → ℂ} {a b d M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hu : Integrable (fun y => exp (-((b + d : ℝ) : ℂ) * l y) * u y) μ)
    {J : ℂ → ℂ} (hJ : FinOrder J) (hb : ∀ s : ℂ, s.re = b → J s = ∫ y, exp (-(s + d) * l y) * u y ∂μ)
    (ha : ∀ s : ℂ, s.re = a → ‖J s‖ ≤ M * (1 + s.im ^ 2)⁻¹) (x : ℝ) :
    ‖∫ y, η (l y - x) * u y ∂μ‖ ≤ M * (Real.exp |a + d| * Real.exp ((a + d) * x)) / 2 := by
  have hc := h.sm
  have hs := h.cs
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
  have hJb := strip hJ hab (C := max M (∫ y, ‖exp (-((b + d : ℝ) : ℂ) * l y) * u y‖ ∂μ))
    (fun s h => le_max_of_le_left ((ha s h).trans (mul_le_of_le_one_right hM (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))))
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
  have e3 : ‖∫ t : ℝ, F (a + t * I)‖ ≤ ∫ t : ℝ, M * (Real.exp |a + d| * Real.exp ((a + d) * x)) * (1 + t ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (.of_forall fun t => ?_)
    have e' : ‖exp (((a : ℂ) + t * I + d) * x)‖ = Real.exp ((a + d) * x) := by simp [norm_exp]
    have h1 : ‖J (a + t * I)‖ ≤ M * (1 + t ^ 2)⁻¹ := by simpa using ha (a + t * I) (by simp)
    have h2 : ‖lap η (a + t * I + d)‖ ≤ Real.exp |a + d| := by simpa using lap_le h (a + t * I + d)
    simp only [hF, norm_mul]
    rw [e', mul_right_comm M]
    gcongr
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at e3
  rw [e1, ← e2, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left e3 (by positivity)).trans (le_of_eq ?_)
  have := Real.pi_pos
  field_simp

theorem slices (hl : Measurable l) {k : X → ℂ} (hk : Integrable k μ) {Φ : ℝ → X → ℂ} (hm : Measurable fun p : X × ℝ => Φ p.2 p.1)
    (hc : ∀ y, Continuous fun x => Φ x y) (h1 : ∀ x y, ‖Φ x y‖ ≤ 1) {p B : ℝ} (h0 : ∀ x ∉ Icc p (p + 2), ∀ y, Φ x y = 0)
    (hB : ∀ η, Small η → ∀ x ∈ Icc p (p + 2), ‖∫ y, η (l y - x) * k y * Φ x y ∂μ‖ ≤ B) : ‖∫ y, k y * Φ (l y) y ∂μ‖ ≤ B * 2 := by
  let φ (i : ℕ) : ContDiffBump (0 : ℝ) := ⟨1 / ((i : ℝ) + 1) / 2, 1 / ((i : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  let η (i : ℕ) (t : ℝ) : ℂ := ((φ i).normed volume t : ℝ)
  have nη (i t) : ‖η i t‖ = (φ i).normed volume t := by
    rw [norm_real, Real.norm_of_nonneg ((φ i).nonneg_normed t)]
  have sη (i) : Small (η i) := by
    refine ⟨ofRealCLM.contDiff.comp (φ i).contDiff_normed, (φ i).hasCompactSupport_normed.comp_left ofReal_zero, fun t ht => ?_, ?_⟩
    · have : t ∈ Function.support ((φ i).normed volume) := fun e => ht (by simp [η, e])
      rw [(φ i).support_normed_eq, mem_ball_zero_iff] at this
      exact this.le.trans (div_le_self zero_le_one (le_add_of_nonneg_left i.cast_nonneg))
    · simp only [nη, (φ i).integral_normed, le_rfl]
  have mη (i) : Measurable fun q : X × ℝ => η i (l q.1 - q.2) * Φ q.2 q.1 :=
    ((sη i).sm.continuous.measurable.comp ((hl.comp measurable_fst).sub measurable_snd)).mul hm
  have lim : Tendsto (fun i => ∫ y, k y * ∫ x, η i (l y - x) * Φ x y ∂volume ∂μ) atTop (𝓝 (∫ y, k y * Φ (l y) y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun i => hk.1.mul ?_) hk.norm (fun i => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · exact (mη i).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ((norm_integral_le_of_norm_le ((φ i).integrable_normed.comp_sub_left (l y))
        (.of_forall fun x => ?_)).trans (le_of_eq ?_))
      · rw [norm_mul, ← nη]
        exact mul_le_of_le_one_right (norm_nonneg _) (h1 x y)
      · rw [integral_sub_left_eq_self ((φ i).normed volume), (φ i).integral_normed]
    · refine Tendsto.const_mul _ ((ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := φ)
        tendsto_one_div_add_atTop_nhds_zero_nat (hc y) (l y)).congr fun i => ?_)
      rw [convolution_lsmul_swap]
      simp only [η, real_smul]
  refine le_of_tendsto' lim.norm fun i => ?_
  obtain ⟨C, hC⟩ := (sη i).sm.continuous.bounded_above_of_compact_support (sη i).cs
  have hi : Integrable (fun q : X × ℝ => k q.1 * (η i (l q.1 - q.2) * Φ q.2 q.1)) (μ.prod (volume.restrict (Icc p (p + 2)))) :=
    (hk.comp_fst _).mul_bdd (c := C) (mη i).aestronglyMeasurable (.of_forall fun q => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h1 _ _)).trans (hC _))
  have e (y) : k y * ∫ x, η i (l y - x) * Φ x y = ∫ x in Icc p (p + 2), k y * (η i (l y - x) * Φ x y) := by
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h0 x hx, mul_zero]]
  simp only [e]
  rw [integral_integral_swap (f := fun y x => k y * (η i (l y - x) * Φ x y)) hi]
  refine (norm_setIntegral_le_of_norm_le_const (C := B) measure_Icc_lt_top fun x hx => ?_).trans (le_of_eq (by simp))
  simpa only [mul_assoc, mul_left_comm] using hB _ (sη i) x hx

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Mellin
