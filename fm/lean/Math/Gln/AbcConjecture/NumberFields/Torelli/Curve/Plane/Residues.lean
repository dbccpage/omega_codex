import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.Laplacian

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_ev_sphere {P : ℂ → Prop} (h : ∀ᶠ u in 𝓝[≠] c, P u) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ ∀ u ∈ sphere c s, P u := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  refine ⟨hs.1, fun u hu => hP ?_ ?_⟩
  · rw [mem_sphere] at hu; rw [hu]; exact hs.2
  · rintro rfl; rw [mem_sphere, dist_self] at hu; exact hs.1.ne hu

theorem Plane_ev_nhds {P : ℂ → Prop} (h : ∀ᶠ u in 𝓝[≠] c, P u) : ∃ ε > 0, ∀ u, u ≠ c → dist u c < ε → P u := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  exact ⟨ε, hε, fun u hu hd => hP hd hu⟩

theorem Plane_circle_ev (e : f =ᶠ[𝓝[≠] c] g) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * π * I : ℂ)⁻¹ * (∮ z in C(c, s), f z) = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), g z := by
  filter_upwards [Plane_ev_sphere e] with s hs
  rw [circleIntegral.integral_congr hs.1.le hs.2]

theorem Plane_circle_eq {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) (h : DifferentiableOn ℂ f (closedBall c s \ {c})) :
    (∮ z in C(c, t), f z) = ∮ z in C(c, s), f z := by
  refine (circleIntegral_eq_of_differentiable_on_annulus_off_countable ht hts countable_empty
    (h.continuousOn.mono (diff_subset_diff_right (singleton_subset_iff.2 (mem_ball_self ht)))) ?_).symm
  intro u hu
  have hu' : u ∈ ball c s \ {c} := ⟨hu.1.1, fun h' => hu.1.2 (by rw [mem_singleton_iff.1 h']; exact mem_closedBall_self ht.le)⟩
  exact h.differentiableAt (mem_of_superset ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hu')
    (diff_subset_diff_left ball_subset_closedBall))

theorem Plane_hasResC_disc {s : ℝ} (hs : 0 < s) (h : DifferentiableOn ℂ f (closedBall c s \ {c})) :
    HasResC f c ((2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hs] with t ht
  rw [Plane_circle_eq ht.1 ht.2 h]

theorem meromorphicAt_analyticOn_punctured_disc (hf : MeromorphicAt f c) : ∃ s > 0, AnalyticOnNhd ℂ f (closedBall c s \ {c}) := by
  obtain ⟨ε, hε, hP⟩ := Plane_ev_nhds hf.eventually_analyticAt
  refine ⟨ε / 2, by positivity, fun u hu => hP u hu.2 ?_⟩
  have := mem_closedBall.1 hu.1
  linarith

theorem exists_analyticOnNhd_closedBall (hg : AnalyticAt ℂ g c) : ∃ s > 0, AnalyticOnNhd ℂ g (closedBall c s) := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hg.eventually_analyticAt
  refine ⟨ε / 2, by positivity, fun u hu => hP ?_⟩
  have := mem_closedBall.1 hu
  linarith

theorem HasResC.congr (h : HasResC f c r) (e : f =ᶠ[𝓝[≠] c] g) : HasResC g c r :=
  Tendsto.congr' (Plane_circle_ev e) h
theorem HasResC.planeResidue_eq_of_hasResidue (h : HasResC f c r) : planeResidue f c = r := h.limUnder_eq
theorem planeResidue_congr (e : f =ᶠ[𝓝[≠] c] g) : planeResidue f c = planeResidue g c := by
  simp only [planeResidue, limUnder]
  rw [Filter.map_congr (Plane_circle_ev e)]

theorem Plane_circleIntegrable (hf : ∀ᶠ u in 𝓝[≠] c, ContinuousAt f u) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), CircleIntegrable f c s := by
  filter_upwards [Plane_ev_sphere hf] with s hs
  exact ContinuousOn.circleIntegrable hs.1.le fun u hu => (hs.2 u hu).continuousWithinAt

theorem HasResC.add {r' : ℂ} (h : HasResC f c r) (h' : HasResC g c r') (hf : ∀ᶠ u in 𝓝[≠] c, ContinuousAt f u)
    (hg : ∀ᶠ u in 𝓝[≠] c, ContinuousAt g u) : HasResC (fun u => f u + g u) c (r + r') := by
  refine Tendsto.congr' ?_ (Tendsto.add h h')
  filter_upwards [Plane_circleIntegrable hf, Plane_circleIntegrable hg] with s h1 h2
  rw [circleIntegral.integral_add h1 h2, mul_add]
theorem HasResC.const_mul (h : HasResC f c r) (a : ℂ) : HasResC (fun u => a * f u) c (a * r) := by
  refine Tendsto.congr' (Eventually.of_forall fun s => ?_) (Tendsto.const_mul a h)
  show _ = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), a * f z
  rw [circleIntegral.integral_const_mul]; ring

theorem hasResC_of_tendsto (hf : ∀ᶠ u in 𝓝[≠] c, ContinuousAt f u)
    (h : Tendsto (fun u => (u - c) * f u) (𝓝[≠] c) (𝓝 r)) : HasResC f c r := by
  rw [HasResC, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hP⟩ := Plane_ev_nhds (hf.and ((Metric.tendsto_nhds.1 h) (ε / 2) (by positivity)))
  refine ⟨δ, hδ, fun {s} hs hsd => ?_⟩
  have hs0 : (0 : ℝ) < s := hs
  have hsδ : s < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hsd; exact hsd
  have hpt : ∀ θ : ℝ, ContinuousAt f (circleMap c s θ) ∧ dist ((circleMap c s θ - c) * f (circleMap c s θ)) r < ε / 2 :=
    fun θ => by
      have hd : dist (circleMap c s θ) c < δ := by
        rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hs0]; exact hsδ
      exact hP _ (circleMap_ne_center hs0.ne') hd
  set G : ℝ → ℂ := fun θ => (circleMap c s θ - c) * f (circleMap c s θ) with hGdef
  have hG : Continuous G := continuous_iff_continuousAt.2 fun θ =>
    ((continuous_circleMap c s).continuousAt.sub continuousAt_const).mul
      ((hpt θ).1.comp (continuous_circleMap c s).continuousAt)
  have e : (2 * π * I : ℂ)⁻¹ * (∮ z in C(c, s), f z) - r = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, (G θ - r) := by
    rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
    have : ∀ θ, deriv (circleMap c s) θ • f (circleMap c s θ) = I * G θ := fun θ => by
      simp only [G, deriv_circleMap, circleMap_sub_center, smul_eq_mul]; ring
    simp only [circleIntegral, this, intervalIntegral.integral_const_mul]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [Complex.real_smul]
    push_cast
    ring
  rw [dist_eq_norm, e, norm_mul]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := ε / 2)
    (f := fun θ => G θ - r) (fun θ _ => by rw [← dist_eq_norm]; exact (hpt θ).2.le)
  have hn : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]; congr 1; rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
  rw [hn]
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hb
  calc (2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * π, (G θ - r)‖ ≤ (2 * π)⁻¹ * (ε / 2 * (2 * π)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ < ε := by field_simp; linarith

theorem hasResC_of_meromorphicAt (h : MeromorphicAt f c) : HasResC f c (planeResidue f c) := by
  obtain ⟨s, hs, hA⟩ := meromorphicAt_analyticOn_punctured_disc h
  have := Plane_hasResC_disc hs hA.differentiableOn
  rwa [this.planeResidue_eq_of_hasResidue]
theorem planeResidue_eq_circleIntegral {s : ℝ} (hs : 0 < s) (h : AnalyticOnNhd ℂ f (closedBall c s \ {c})) :
    planeResidue f c = (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, s), f z := (Plane_hasResC_disc hs h.differentiableOn).planeResidue_eq_of_hasResidue

theorem meromorphicAt_eventually_continuousAt (h : MeromorphicAt f c) : ∀ᶠ u in 𝓝[≠] c, ContinuousAt f u :=
  h.eventually_analyticAt.mono fun _ hu => hu.continuousAt

theorem planeResidue_add (hf : MeromorphicAt f c) (hg : MeromorphicAt g c) :
    planeResidue (fun u => f u + g u) c = planeResidue f c + planeResidue g c :=
  ((hasResC_of_meromorphicAt hf).add (hasResC_of_meromorphicAt hg) (meromorphicAt_eventually_continuousAt hf) (meromorphicAt_eventually_continuousAt hg)).planeResidue_eq_of_hasResidue
theorem planeResidue_const_mul (hf : MeromorphicAt f c) (a : ℂ) : planeResidue (fun u => a * f u) c = a * planeResidue f c :=
  ((hasResC_of_meromorphicAt hf).const_mul a).planeResidue_eq_of_hasResidue

theorem planeResidue_eq_zero_of_analyticAt (hg : AnalyticAt ℂ g c) : planeResidue g c = 0 := by
  obtain ⟨s, hs, hA⟩ := exists_analyticOnNhd_closedBall hg
  rw [planeResidue_eq_circleIntegral hs (fun u hu => hA u hu.1), circleIntegral_eq_zero_of_differentiable_on_off_countable hs.le
    countable_empty hA.continuousOn (fun u hu => (hA u (ball_subset_closedBall hu.1)).differentiableAt), mul_zero]

theorem Plane_order_nonneg (hf : MeromorphicAt f c) (h : 0 ≤ meromorphicOrderAt f c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ f =ᶠ[𝓝[≠] c] g := by
  cases hn : meromorphicOrderAt f c with
  | top => exact ⟨0, analyticAt_const, meromorphicOrderAt_eq_top_iff.1 hn⟩
  | coe n =>
    rw [hn] at h
    have hn0 : 0 ≤ n := by exact_mod_cast h
    obtain ⟨g, hg, -, e⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn
    refine ⟨fun u => (u - c) ^ n.toNat * g u, by fun_prop, e.mono fun u hu => ?_⟩
    show _ = (u - c) ^ n.toNat * g u
    rw [hu, smul_eq_mul, ← zpow_natCast, Int.toNat_of_nonneg hn0]

theorem planeResidue_eq_zero_of_order_nonneg (hf : MeromorphicAt f c) (h : 0 ≤ meromorphicOrderAt f c) : planeResidue f c = 0 := by
  obtain ⟨g, hg, e⟩ := Plane_order_nonneg hf h
  rw [planeResidue_congr e, planeResidue_eq_zero_of_analyticAt hg]

theorem planeResidue_div_pow (hg : AnalyticAt ℂ g c) (n : ℕ) :
    planeResidue (fun u => g u / (u - c) ^ (n + 1)) c = iteratedDeriv n g c / n.factorial := by
  obtain ⟨s, hs, hA⟩ := exists_analyticOnNhd_closedBall hg
  set R : NNReal := ⟨s, hs.le⟩
  have hR : (0 : NNReal) < R := hs
  have hp := (hA.differentiableOn : DifferentiableOn ℂ g (closedBall c (R : ℝ))).hasFPowerSeriesOnBall hR
  have hfac := hp.factorial_smul (1 : ℂ) n
  rw [cauchyPowerSeries_apply, ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have e : ∀ u, ((1 : ℂ) / (u - c)) ^ n • (u - c)⁻¹ • g u = g u / (u - c) ^ (n + 1) := fun u => by
    rw [smul_eq_mul, smul_eq_mul, one_div, inv_pow, div_eq_mul_inv, pow_succ, mul_inv]; ring
  simp only [e] at hfac
  simp only [smul_eq_mul, nsmul_eq_mul] at hfac
  have hR' : ((R : ℝ)) = s := rfl
  rw [hR'] at hfac
  have hA' : AnalyticOnNhd ℂ (fun u => g u / (u - c) ^ (n + 1)) (closedBall c s \ {c}) := fun u hu => by
    have := (hA u hu.1).div (by fun_prop : AnalyticAt ℂ (fun u => (u - c) ^ (n + 1)) u)
      (pow_ne_zero _ (sub_ne_zero.2 hu.2))
    exact this
  rw [planeResidue_eq_circleIntegral hs hA', ← hfac]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem planeResidue_ne_zero_of_simple_pole (hf : MeromorphicAt f c) (h : meromorphicOrderAt f c = (-1 : ℤ)) : planeResidue f c ≠ 0 := by
  obtain ⟨g, hg, hg0, e⟩ := (meromorphicOrderAt_eq_int_iff hf).1 h
  have e' : f =ᶠ[𝓝[≠] c] fun u => g u / (u - c) ^ (0 + 1) := e.mono fun u hu => by
    show _ = g u / (u - c) ^ (0 + 1)
    rw [hu, smul_eq_mul, zpow_neg_one, zero_add, pow_one, div_eq_mul_inv, mul_comm]
  rw [planeResidue_congr e', planeResidue_div_pow hg 0]
  simpa using hg0

theorem planeResidue_deriv (hf : MeromorphicAt f c) : planeResidue (deriv f) c = 0 := by
  obtain ⟨s, hs, hA⟩ := meromorphicAt_analyticOn_punctured_disc hf
  have hd : AnalyticOnNhd ℂ (deriv f) (closedBall c s \ {c}) := hA.deriv
  rw [planeResidue_eq_circleIntegral hs hd, circleIntegral.integral_eq_zero_of_hasDerivWithinAt hs.le (fun u hu =>
    (hA u ⟨sphere_subset_closedBall hu, fun h' => by
      rw [mem_singleton_iff.1 h', mem_sphere, dist_self] at hu; exact hs.ne hu⟩).differentiableAt.hasDerivAt.hasDerivWithinAt),
    mul_zero]

end AbcNumberFields.Torelli
