import Gln.ForMathlib.Probability.Edgeworth.Proof.FejerKernel

open MeasureTheory Filter Topology Set Complex Science.Edgeworth

namespace Science.PrimeNumberTheorem

private lemma fejer_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∫ u in {u : ℝ | R < |u|}, fejerKernel u ≤ ε := by
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fejerKernel)
    (s := fun n : ℕ => {u : ℝ | (n : ℝ) + 1 < |u|})
    (fun n => measurableSet_lt measurable_const (by fun_prop))
    (fun a b hab u hu => by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      simp only [Set.mem_ofPred_eq] at *; linarith) ⟨0, integrable_fejerKernel.integrableOn⟩
  have he : ⋂ n : ℕ, {u : ℝ | (n : ℝ) + 1 < |u|} = ∅ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_ge |u|
    exact ⟨n, by linarith⟩
  rw [he] at h
  simp only [Measure.restrict_empty, integral_zero_measure] at h
  obtain ⟨n, hn⟩ := (h.eventually (ge_mem_nhds hε)).exists
  exact ⟨n + 1, by positivity, hn⟩

private lemma tendsto_zero_of_smoothed {D : ℝ → ℝ} {m b : ℝ} (hD : Measurable D) (hb : ∀ x, |D x| ≤ b)
    (hm : 0 < m) (hmono : ∀ x s, 0 < x → 0 ≤ s → D x - m * s ≤ D (x + s))
    (hΔ : ∀ T : ℝ, 0 < T →
      Tendsto (fun x => ∫ u, D (x - u / T) * fejerKernel u) atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := integral_fejerKernel_pos
  set c := ∫ u, fejerKernel u with hcdef
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  obtain ⟨R, hR, hτ⟩ := fejer_tail (ε := ε * c / (8 * (b + 1))) (by positivity)
  set T := 8 * m * R / ε with hTdef
  have hT : 0 < T := by positivity
  have hmT : m * (2 * R / T) = ε / 4 := by rw [hTdef]; field_simp; ring
  have hS : MeasurableSet {u : ℝ | R < |u|} := measurableSet_lt measurable_const (by fun_prop)
  have hint : ∀ x, Integrable fun u => D (x - u / T) * fejerKernel u := fun x =>
    integrable_fejerKernel.bdd_mul (c := b) (hD.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun u => hb _)
  have hI : ∀ p q : ℝ, Integrable fun u =>
      p * fejerKernel u + q * {u : ℝ | R < |u|}.indicator fejerKernel u := fun p q =>
    (integrable_fejerKernel.const_mul p).add ((integrable_fejerKernel.indicator hS).const_mul q)
  have hV : ∀ p q : ℝ,
      ∫ u, (p * fejerKernel u + q * {u : ℝ | R < |u|}.indicator fejerKernel u) =
      p * c + q * ∫ u in {u : ℝ | R < |u|}, fejerKernel u := fun p q => by
    rw [integral_add (integrable_fejerKernel.const_mul p)
      ((integrable_fejerKernel.indicator hS).const_mul q),
      integral_const_mul, integral_const_mul, integral_indicator hS]
  have hτ0 : 0 ≤ ∫ u in {u : ℝ | R < |u|}, fejerKernel u :=
    integral_nonneg fun u => fejerKernel_nonneg u
  set τ := ∫ u in {u : ℝ | R < |u|}, fejerKernel u
  have h3 : 2 * b * τ ≤ ε / 4 * c := by
    rw [le_div_iff₀ (by positivity)] at hτ
    nlinarith
  have hev := Metric.tendsto_nhds.1 (hΔ T hT) (ε / 4 * c) (by positivity)
  have e1 := (tendsto_atTop_add_const_right atTop (R / T) tendsto_id).eventually hev
  have e2 := (tendsto_atTop_add_const_right atTop (-(R / T)) tendsto_id).eventually hev
  filter_upwards [e1, e2, eventually_gt_atTop (2 * R / T)] with x h1 h2 hx
  simp only [id, dist_zero_right, Real.norm_eq_abs, ← sub_eq_add_neg] at h1 h2 ⊢
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have up : (D x - ε / 4) * c + (-(2 * b)) * τ ≤ ε / 4 * c := by
    rw [← hV]
    refine le_trans (integral_mono (hI _ _) (hint (x + R / T)) fun u => ?_)
      ((le_abs_self _).trans h1.le)
    have hk := fejerKernel_nonneg u
    by_cases hu : R < |u|
    · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_true]
      have := abs_le.1 (hb x); have := abs_le.1 (hb (x + R / T - u / T))
      nlinarith
    · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_false, mul_zero, add_zero]
      have hu' := abs_le.1 (not_lt.1 hu)
      have h1 := hmono x ((R - u) / T) hx0 (div_nonneg (by linarith) hT.le)
      have h2 : m * ((R - u) / T) ≤ m * (2 * R / T) := by gcongr; linarith
      rw [show x + (R - u) / T = x + R / T - u / T by ring] at h1
      gcongr; linarith
  have lo : -(ε / 4 * c) ≤ (D x + ε / 4) * c + (2 * b) * τ := by
    rw [← hV]
    refine le_trans (abs_le.1 h2.le).1 (integral_mono (hint _) (hI _ _) fun u => ?_)
    have hk := fejerKernel_nonneg u
    by_cases hu : R < |u|
    · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_true]
      have := abs_le.1 (hb x); have := abs_le.1 (hb (x - R / T - u / T))
      nlinarith
    · simp only [Set.indicator, Set.mem_ofPred_eq, hu, ite_false, mul_zero, add_zero]
      have hu' := abs_le.1 (not_lt.1 hu)
      have h0 : (R + u) / T ≤ 2 * R / T := by gcongr; linarith
      have h1 := hmono (x - R / T - u / T) ((R + u) / T)
        (by rw [add_div] at h0; linarith) (div_nonneg (by linarith) hT.le)
      have h2 : m * ((R + u) / T) ≤ m * (2 * R / T) := by gcongr
      rw [show x - R / T - u / T + (R + u) / T = x by ring] at h1
      gcongr; linarith
  rw [abs_lt]
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hc.le; nlinarith [mul_pos hε hc]
  · refine lt_of_mul_lt_mul_right ?_ hc.le; nlinarith [mul_pos hε hc]

private lemma laplace_fejer {D : ℝ → ℝ} {b : ℝ} {H : ℂ → ℂ} (hD : Measurable D) (hb : ∀ x, |D x| ≤ b)
    (hH : ∀ s : ℂ, 0 < s.re → ∫ v in Ioi (0 : ℝ), (D v : ℂ) * exp (-(s * v)) = H s)
    (T x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ v in Ioi (0 : ℝ), (D v : ℂ) * exp (-(ε * v)) * (fejerKernel (T * (x - v)) : ℂ) =
      ∫ t in (-1 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * exp (-(t * (T * x) * I)) * H (ε - t * T * I) := by
  have h1 : ∀ t : ℝ, ((1 - |t| : ℝ) : ℂ) * exp (-(t * (T * x) * I)) * H (ε - t * T * I) =
      ∫ v in Ioi (0 : ℝ), (D v : ℂ) * exp (-(ε * v)) *
        (((1 - |t| : ℝ) : ℂ) * exp (-(t * (T * (x - v) : ℝ) * I))) := by
    intro t
    rw [← hH _ (by simpa using hε), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have : exp (-(t * (T * x) * I)) * exp (-((ε - t * T * I) * v)) =
        exp (-(ε * v)) * exp (-(t * (T * (x - v) : ℝ) * I)) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    simp only
    linear_combination (D v : ℂ) * ((1 - |t| : ℝ) : ℂ) * this
  simp_rw [h1]
  rw [intervalIntegral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [intervalIntegral.integral_const_mul, ← fejerKernel_eq_fourier]
  · have hi : Integrable (fun p : ℝ × ℝ => |1 - abs p.1| * (b * Real.exp (-ε * p.2)))
        ((volume.restrict (uIoc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      refine Integrable.mul_prod (f := fun t : ℝ => |1 - abs t|)
        (g := fun v : ℝ => b * Real.exp (-ε * v)) ?_ ((exp_neg_integrableOn_Ioi 0 hε).const_mul b)
      exact (intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) _ _))
    refine hi.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · have : Measurable fun p : ℝ × ℝ => (D p.2 : ℂ) :=
        measurable_ofReal.comp (hD.comp measurable_snd)
      exact (this.mul (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop))
    · simp only [Function.uncurry, norm_mul, norm_real, norm_exp, Real.norm_eq_abs]
      have e1 : (-((ε : ℂ) * p.2)).re = -ε * p.2 := by simp
      have e2 : (-((p.1 : ℂ) * (T * (x - p.2) : ℝ) * I)).re = 0 := by simp
      rw [e1, e2, Real.exp_zero, mul_one, mul_comm]
      gcongr
      exact hb _

private lemma fejer_boundary {D : ℝ → ℝ} {b : ℝ} {H : ℂ → ℂ} (hD : Measurable D) (hb : ∀ x, |D x| ≤ b)
    (hH : ∀ s : ℂ, 0 < s.re → ∫ v in Ioi (0 : ℝ), (D v : ℂ) * exp (-(s * v)) = H s)
    (hc : ContinuousOn H {s | 0 ≤ s.re}) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∫ v in Ioi (0 : ℝ), (D v : ℂ) * (fejerKernel (T * (x - v)) : ℂ) =
      ∫ t in (-1 : ℝ)..1, ((1 - |t| : ℝ) : ℂ) * exp (-(t * (T * x) * I)) * H (-(t * T * I)) := by
  have hK : Integrable fun v : ℝ => fejerKernel (T * (x - v)) :=
    (integrable_fejerKernel.comp_mul_left' hT.ne').comp_sub_left x
  have hKc := continuous_fejerKernel
  have L : Tendsto (fun ε : ℝ => ∫ v in Ioi (0 : ℝ),
      (D v : ℂ) * exp (-(ε * v)) * (fejerKernel (T * (x - v)) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ v in Ioi (0 : ℝ), (D v : ℂ) * (fejerKernel (T * (x - v)) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => b * fejerKernel (T * (x - v))) (Eventually.of_forall fun ε => ?_) ?_
      (hK.const_mul b).integrableOn (ae_of_all _ fun v => ?_)
    · exact Measurable.aestronglyMeasurable (((measurable_ofReal.comp hD).mul
        (Continuous.measurable (by fun_prop))).mul (Continuous.measurable (by fun_prop)))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      simp only [norm_mul, norm_real, norm_exp, Real.norm_eq_abs,
        abs_of_nonneg (fejerKernel_nonneg _)]
      have e1 : Real.exp (-((ε : ℂ) * v)).re ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_pos (mem_Ioi.1 hε) (mem_Ioi.1 hv)
        simp; linarith
      refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg _)
      exact (mul_le_of_le_one_right (abs_nonneg _) e1).trans (hb _)
    · refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hcont : Continuous fun ε : ℝ => ∫ t in (-1 : ℝ)..1,
      ((1 - |t| : ℝ) : ℂ) * exp (-(t * (T * x) * I)) * H ((max ε 0 : ℝ) - t * T * I) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    refine Continuous.mul (by fun_prop) ?_
    exact hc.comp_continuous (f := fun p : ℝ × ℝ => ((max p.1 0 : ℝ) : ℂ) - p.2 * T * I)
      (by fun_prop) fun p => by simp
  have R := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [max_self, ofReal_zero, zero_sub] at R
  refine tendsto_nhds_unique L (R.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [laplace_fejer hD hb hH T x hε, max_eq_left (le_of_lt hε)]

theorem tendsto_zero_of_laplace {D : ℝ → ℝ} {m b : ℝ} {H : ℂ → ℂ} (hD : Measurable D)
    (hb : ∀ x, |D x| ≤ b) (h0 : ∀ x ≤ 0, D x = 0) (hm : 0 < m)
    (hmono : ∀ x s, 0 < x → 0 ≤ s → D x - m * s ≤ D (x + s))
    (hH : ∀ s : ℂ, 0 < s.re → ∫ v in Ioi (0 : ℝ), (D v : ℂ) * exp (-(s * v)) = H s)
    (hc : ContinuousOn H {s | 0 ≤ s.re}) : Tendsto D atTop (𝓝 0) := by
  refine tendsto_zero_of_smoothed hD hb hm hmono fun T hT => ?_
  set f : ℝ → ℂ := (Ioc (-1 : ℝ) 1).indicator fun t => ((1 - |t| : ℝ) : ℂ) * H (-(t * T * I))
  have RL := (Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
  have hw : Tendsto (fun x : ℝ => T / (2 * Real.pi) * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have key : ∀ x : ℝ, ((∫ u, D (x - u / T) * fejerKernel u : ℝ) : ℂ) =
      T * ∫ v : ℝ, Real.fourierChar (-(v * (T / (2 * Real.pi) * x))) • f v := by
    intro x
    have a1 : ∫ u, D (x - u / T) * fejerKernel u = T * ∫ v, D v * fejerKernel (T * (x - v)) := by
      have := Measure.integral_comp_mul_left (fun u => D (x - u / T) * fejerKernel u) T
      rw [abs_of_pos (inv_pos.2 hT), smul_eq_mul] at this
      rw [← inv_mul_eq_iff_eq_mul₀ hT.ne', ← this, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp [mul_div_cancel_left₀ _ hT.ne']
    have a2 : ∫ v, D v * fejerKernel (T * (x - v)) =
        ∫ v in Ioi (0 : ℝ), D v * fejerKernel (T * (x - v)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
        rw [h0 v (not_lt.1 hv), zero_mul]).symm
    rw [a1, a2, ofReal_mul, ← integral_complex_ofReal]
    congr 1
    push_cast
    refine (fejer_boundary hD hb hH hc hT x).trans ?_
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioc (-1 : ℝ) 1
    · simp only [f, indicator_of_mem ht, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      have : ((2 * Real.pi * -(t * (T / (2 * Real.pi) * x)) : ℝ) : ℂ) * I =
          -(t * (T * x) * I) := by
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast; field_simp
      rw [this]; ring
    · simp [f, indicator_of_notMem ht]
  have := (continuous_re.tendsto _).comp ((RL.comp hw).const_mul (T : ℂ))
  simp only [mul_zero, zero_re] at this
  refine this.congr fun x => ?_
  simp only [Function.comp]
  rw [← key, ofReal_re]

end Science.PrimeNumberTheorem
