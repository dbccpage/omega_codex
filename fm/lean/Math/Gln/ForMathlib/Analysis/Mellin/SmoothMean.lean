import Gln.ForMathlib.Analysis.Mellin.Laplace
later_mathlib

open Complex Filter FourierTransform MeasureTheory Set Topology
open scoped ContDiff Real SchwartzMap

def HasSmoothMean (w : ℝ → ℂ) (c : ℂ) : Prop :=
  ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
    (∀ᶠ T in atTop, IntegrableOn (fun x => p x • w (T * x)) (Ioi 0)) ∧
      Tendsto (fun T => ∫ x in Ioi 0, p x • w (T * x)) atTop (𝓝 ((∫ x in Ioi 0, p x) • c))

namespace HasSmoothMean

variable {w w' : ℝ → ℂ} {c c' : ℂ}

theorem const (c : ℂ) : HasSmoothMean (fun _ => c) c := fun _ smooth compact =>
  have integrable := (smooth.continuous.integrable_of_hasCompactSupport compact).smul_const c
  ⟨.of_forall fun _ =>
    integrable.integrableOn, by simp only [integral_smul_const, tendsto_const_nhds]⟩

theorem mul_add (b : ℂ) (hw : HasSmoothMean w c) (hw' : HasSmoothMean w' c') :
    HasSmoothMean (fun u => b * w u + w' u) (b * c + c') := fun p smooth compact => by
  obtain ⟨integrable, limit⟩ := hw p smooth compact
  obtain ⟨integrable', limit'⟩ := hw' p smooth compact
  simp only [smul_add, ← mul_smul_comm]
  have both := integrable.and integrable'
  refine ⟨both.mono fun T hT => (hT.1.const_mul b).add hT.2, ?_⟩
  refine ((limit.const_mul b).add limit').congr' (both.mono fun T hT => ?_)
  simp only [integral_add (hT.1.const_mul b) hT.2, integral_const_mul]

theorem eventually_sum_mul_le (hw : HasSmoothMean w c) {b : ℝ} (hb : b < c.re) : ∀ᶠ T in atTop,
    ∀ {ι : Type} (S : Finset ι) {a t : ι → ℝ} {B : ℝ}, (∀ i, 0 ≤ a i) → (∀ i ∈ S, T ≤ t i) →
      (∀ y ∈ Ioo 1 3, ∑ i ∈ S, a i * (w (t i * y)).re ≤ B) → ∑ i ∈ S, a i * b ≤ B := by
  let bump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let p := bump.normed volume
  have support {y} (ne : p y ≠ 0) : y ∈ Ioo 1 3 := by
    convert bump.support_normed_eq.subset ne
    norm_num [Real.ball_eq_Ioo]
  have total : ∫ y in Ioi 0, p y = 1 := (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy => of_not_not fun ne => hy (one_pos.trans (support ne).1)).trans bump.integral_normed
  let f (t y : ℝ) := (p y • w (t * y)).re
  have means : ∀ᶠ t in atTop, IntegrableOn (f t) (Ioi 0) ∧ b ≤ ∫ y in Ioi 0, f t y := by
    obtain ⟨integrable, limit⟩ := hw p bump.contDiff_normed bump.hasCompactSupport_normed
    filter_upwards [((continuous_re.tendsto _).comp limit).eventually_const_le (by simpa [total]),
      integrable] with t le ht
    exact ⟨ht.re, le.trans_eq (integral_re ht).symm⟩
  filter_upwards [eventually_forall_ge_atTop.2 means] with T means ι S a t B ha ht le
  have term (i) (hi : i ∈ S) : IntegrableOn (fun y => a i * f (t i) y) (Ioi 0) :=
    (means _ (ht i hi)).1.const_mul _
  have bound (y) : ∑ i ∈ S, a i * f (t i) y ≤ p y * B := by
    obtain zero | ne := eq_or_ne (p y) 0
    · simp [f, zero]
    calc _ = p y * ∑ i ∈ S, a i * (w (t i * y)).re := by simp [f, Finset.mul_sum, mul_left_comm]
      _ ≤ p y * B := mul_le_mul_of_nonneg_left (le y (support ne)) (bump.nonneg_normed y)
  calc _ ≤ ∑ i ∈ S, a i * ∫ y in Ioi 0, f (t i) y :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (means _ (ht i hi)).2 (ha i)
    _ = ∫ y in Ioi 0, ∑ i ∈ S, a i * f (t i) y := by
        simp only [integral_finsetSum _ term, integral_const_mul]
    _ ≤ ∫ y in Ioi 0, p y * B := integral_mono (integrable_finsetSum _ term)
        (bump.integrable_normed.mul_const B).integrableOn bound
    _ = B := by rw [integral_mul_const, total, one_mul]

end HasSmoothMean

theorem hasSmoothMean_zero_of_norm_laplace_le {w : ℝ → ℂ} {M : ℝ} (bound : ∀ z : ℂ, z.re ∈ Ioc 0 1 →
    LaplaceConvergent w z ∧ ‖laplace w z‖ ≤ M * (‖z‖ / z.re) ^ 2) : HasSmoothMean w 0 := by
  intro p smooth compact
  let s (t : ℝ) : ℂ := 1 + 2 * π * t * I
  let F (T t x : ℝ) := w (T * x) * exp (-(s t * x))
  have dilate {T : ℝ} (hT : 1 ≤ T) (t : ℝ) :
      IntegrableOn (F T t) (Ioi 0) ∧ ‖∫ x in Ioi 0, F T t x‖ ≤ M / T * ‖s t‖ ^ 2 := by
    have pos : 0 < T := by positivity
    let g (u : ℝ) := w u * exp (-(s t / T * u))
    have F_eq (x) : F T t x = g (T * x) := by simp [F, g, ← mul_assoc, pos.ne']
    have re_eq : (s t / T).re = T⁻¹ := by simp [s]
    obtain ⟨converges, le⟩ := bound (s t / T) (by simp [re_eq, pos, inv_le_one₀, hT])
    rw [funext F_eq, integrableOn_Ioi_comp_mul_left_iff g 0 pos, integral_comp_mul_left_Ioi g 0 pos,
      mul_zero]
    refine ⟨converges, ?_⟩
    calc ‖T⁻¹ • laplace w (s t / T)‖ ≤ ‖T⁻¹‖ * (M * (‖s t / T‖ / T⁻¹) ^ 2) := by
          grw [norm_smul, le, re_eq]
      _ = M / T * ‖s t‖ ^ 2 := by simp [abs_of_pos pos, pos.ne', field]
  obtain ⟨P, inversion⟩ : ∃ P : 𝓢(ℝ, ℂ), ∀ x, 𝓕 P x = p x • exp x :=
    have smooth : ContDiff ℝ ∞ fun x : ℝ => p x • exp x := smooth.smul ofRealCLM.contDiff.cexp
    ⟨𝓕⁻ (compact.smul_right.toSchwartzMap smooth), by simp⟩
  have integrand (T x : ℝ) : p x • w (T * x) = F T 0 x * 𝓕 P x := by
    simp [F, inversion, s, exp_neg, field]
  have shift (T t x : ℝ) : 𝐞 (-innerₗ ℝ x t) • F T 0 x = F T t x := by
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_left_comm, ← exp_add]
    simp only [F, s, innerₗ_apply_apply, Real.inner_apply]
    push_cast
    ring_nf
  have parseval {T : ℝ} (hT : 1 ≤ T) :
      ∫ t, (∫ x in Ioi 0, F T t x) * P t = ∫ x in Ioi 0, F T 0 x * 𝓕 P x := by
    simpa only [shift, VectorFourier.fourierIntegral, flip_innerₗ] using!
      VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (ν := volume)
        Real.continuous_fourierChar (by fun_prop) (dilate hT 0).1 P.integrable
  have moment : Integrable fun t => s t ^ 2 • P t := by
    rw [← SchwartzMap.smulLeftCLM_apply (by fun_prop)]
    exact SchwartzMap.integrable _
  have norm_le (T : ℝ) (hT : 1 ≤ T) := calc ‖∫ x in Ioi 0, F T 0 x * 𝓕 P x‖
    _ = ‖∫ t, (∫ x in Ioi 0, F T t x) * P t‖ := by rw [parseval hT]
    _ ≤ ∫ t, M / T * ‖s t ^ 2 • P t‖ :=
        norm_integral_le_of_norm_le (moment.norm.const_mul _) <| .of_forall fun t => by
          grw [norm_mul, (dilate hT t).2, norm_smul, norm_pow, mul_assoc]
    _ = (M * ∫ t, ‖s t ^ 2 • P t‖) / T := by rw [integral_const_mul, div_mul_eq_mul_div]
  have integrable (T : ℝ) (hT : 1 ≤ T) : IntegrableOn (fun x => F T 0 x * 𝓕 P x) (Ioi 0) :=
    (dilate hT 0).1.mul_bdd (by fun_prop) (.of_forall ((𝓕 P).norm_le_seminorm ℝ))
  simp only [integrand, smul_zero]
  exact ⟨(eventually_ge_atTop 1).mono integrable,
    squeeze_zero_norm' ((eventually_ge_atTop 1).mono norm_le) (tendsto_id.const_div_atTop _)⟩

theorem HasTemperedLaplace.hasSmoothMean {f : ℝ → ℂ} {ρ c : ℂ} (hf : HasTemperedLaplace f ρ.re)
    (residue : (fun s => laplace f s - c / (s - ρ)) =O[𝓝[{s | ρ.re < s.re}] ρ] fun _ => (1 : ℝ)) :
    HasSmoothMean (fun u => f u * exp (-(ρ * u))) c := by
  let w (u : ℝ) := f u * exp (-(ρ * u)) - c
  suffices HasSmoothMean w 0 by simpa [w] using this.mul_add 1 (.const c)
  obtain ⟨A, bound⟩ := hf
  obtain ⟨B, B_pos, near⟩ := residue.exists_pos
  obtain ⟨r, r_pos, near⟩ := Metric.mem_nhdsWithin_iff.1 near.bound
  let M := max B ((|A| + ‖c‖) / r ^ 2)
  refine hasSmoothMean_zero_of_norm_laplace_le (M := M) fun z ⟨pos, le_one⟩ => ?_
  obtain ⟨first, le⟩ := bound (ρ + z) (by simpa)
  obtain ⟨second, value⟩ := laplace_const_mul_exp (ρ := 0) c pos
  have split (u : ℝ) :
      w u * exp (-(z * u)) = f u * exp (-((ρ + z) * u)) - c * exp (0 * u) * exp (-(z * u)) := by
    simp [w, add_mul, exp_add, exp_neg, field]
  have transform : laplace w z = laplace f (ρ + z) - c / (z - 0) := by
    simp only [← value, laplace, split, integral_sub first second]
  refine ⟨(first.sub second).congr (.of_forall fun u => (split u).symm), ?_⟩
  obtain small | large := lt_or_ge ‖z‖ r
  · calc ‖laplace w z‖ ≤ B * (z.re / z.re) ^ 2 := by
          simpa [transform, pos.ne'] using near (a := ρ + z) (by simp [small, pos])
      _ ≤ M * (‖z‖ / z.re) ^ 2 := by
          gcongr
          exacts [le_max_left .., re_le_norm z]
  · calc ‖laplace w z‖ ≤ A / z.re ^ 2 + ‖c‖ / ‖z‖ :=
          transform ▸ norm_sub_le_of_le (by simpa [le_one] using le) (by simp)
      _ ≤ |A| / z.re ^ 2 + ‖c‖ / z.re ^ 2 := by
          gcongr
          exacts [le_abs_self A, (pow_le_of_le_one pos.le le_one two_ne_zero).trans (re_le_norm z)]
      _ = (|A| + ‖c‖) / r ^ 2 * (r / z.re) ^ 2 := by field
      _ ≤ M * (‖z‖ / z.re) ^ 2 := by
          gcongr
          exact le_max_right ..
