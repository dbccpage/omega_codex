import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

lemma jensen_log_norm_le_circleAverage {G : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 |s|)) (h0 : G 0 ≠ 0) :
    Real.log ‖G 0‖ ≤ Real.circleAverage (fun z => Real.log ‖G z‖) 0 s := by
  rw [hG.circleAverage_log_norm hs.ne' h0]
  refine le_add_of_nonneg_left (finsum_nonneg fun u => ?_)
  by_cases hu : u ∈ Metric.closedBall (0:ℂ) |s|
  · rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · apply mul_nonneg
      · exact mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG u
      · have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hle : ‖u‖ ≤ s := by
          simpa [Metric.mem_closedBall, dist_zero_right, abs_of_pos hs] using hu
        apply Real.log_nonneg
        rw [zero_sub, norm_neg, ← div_eq_mul_inv]
        exact (one_le_div hn).mpr hle
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]

theorem log_normSq_le_mean {f : ℂ → ℂ} {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hf : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℂ f z) :
    2 * Real.pi * Real.log (‖f 0‖ ^ 2 + η)
      ≤ ∫ t in (0 : ℝ)..2 * Real.pi, Real.log (‖f (circleMap 0 r t)‖ ^ 2 + η) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖f 0‖ ^ 2 + η := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sqrt (A * η) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; exact Real.sqrt_pos.mpr (mul_pos hApos hη)
  set F : ℂ → ℝ := fun z => Real.log (‖f z‖ ^ 2 + η) with hF
  have hfc : ContinuousOn F (Metric.closedBall 0 r) := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hpos : ‖f z‖ ^ 2 + η ≠ 0 := by positivity
    exact ((((hf z hz').continuousAt.norm.pow 2).add continuousAt_const).log hpos).continuousWithinAt
  have hfa : AnalyticOnNhd ℂ f (Metric.ball 0 r) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (hf z (mem_ball_zero_iff.mp hz).le).differentiableWithinAt) Metric.isOpen_ball
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ,
      G = fun z => (starRingEnd ℂ (f 0) * f z + (η : ℂ)) / (D : ℂ) := ⟨_, rfl⟩
  have hGz : ∀ z, G z = (starRingEnd ℂ (f 0) * f z + (η : ℂ)) / (D : ℂ) := by
    intro z; subst hGdef; rfl
  have hG0 : ‖G 0‖ = A / D := by
    rw [hGz, Complex.conj_mul', norm_div]
    have e : ((‖f 0‖ : ℂ) ^ 2 + (η : ℂ)) = ((A : ℝ) : ℂ) := by rw [hA]; push_cast; ring
    rw [e, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hApos.le,
      Real.norm_of_nonneg hDpos.le]
  have hlogG0 : 2 * Real.log ‖G 0‖ = Real.log A - Real.log η := by
    rw [hG0, Real.log_div hApos.ne' hDpos.ne', hD, Real.log_sqrt (mul_pos hApos hη).le,
      Real.log_mul hApos.ne' hη.ne']
    ring
  have hG0ne : G 0 ≠ 0 := by
    intro h
    have : ‖G 0‖ = 0 := by rw [h, norm_zero]
    rw [hG0] at this
    exact (div_pos hApos hDpos).ne' this
  have hpt : ∀ z, Real.log ‖G z‖ ≤ (2:ℝ)⁻¹ * (F z - Real.log η) := by
    intro z
    have hnum : ‖starRingEnd ℂ (f 0) * f z + (η:ℂ)‖ ≤ ‖f 0‖ * ‖f z‖ + η := by
      calc _ ≤ ‖starRingEnd ℂ (f 0) * f z‖ + ‖(η:ℂ)‖ := norm_add_le _ _
        _ = ‖f 0‖ * ‖f z‖ + η := by
          rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hη.le]
    have hGz' : ‖G z‖ ≤ (‖f 0‖ * ‖f z‖ + η) / D := by
      rw [hGz, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
      exact div_le_div_of_nonneg_right hnum hDpos.le
    have hsq : ‖G z‖ ^ 2 ≤ (‖f z‖ ^ 2 + η) / η := by
      calc ‖G z‖ ^ 2 ≤ ((‖f 0‖ * ‖f z‖ + η) / D) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGz' 2
        _ = (‖f 0‖ * ‖f z‖ + η) ^ 2 / (A * η) := by
          rw [div_pow, hD, Real.sq_sqrt (mul_pos hApos hη).le]
        _ ≤ (‖f z‖ ^ 2 + η) / η := by
          rw [div_le_div_iff₀ (mul_pos hApos hη) hη, hA]
          nlinarith [mul_nonneg (mul_nonneg hη.le hη.le) (sq_nonneg (‖f 0‖ - ‖f z‖)),
            norm_nonneg (f 0), norm_nonneg (f z)]
    have hB : η ≤ ‖f z‖ ^ 2 + η := by nlinarith [sq_nonneg ‖f z‖]
    have hFz : F z = Real.log (‖f z‖ ^ 2 + η) := rfl
    rcases eq_or_lt_of_le (norm_nonneg (G z)) with h | h
    · rw [← h, Real.log_zero, hFz]
      have := Real.log_le_log hη hB
      linarith
    · have h2 : 2 * Real.log ‖G z‖ = Real.log (‖G z‖ ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
      have h3 : Real.log (‖G z‖ ^ 2) ≤ Real.log ((‖f z‖ ^ 2 + η) / η) :=
        Real.log_le_log (by positivity) hsq
      rw [Real.log_div (by positivity) hη.ne'] at h3
      rw [hFz]
      linarith
  have key : ∀ s ∈ Set.Ioo 0 r, Real.log A ≤ Real.circleAverage F 0 s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have habs : |s| = s := abs_of_pos hs0
    have hGa : AnalyticOnNhd ℂ G (Metric.closedBall 0 |s|) := by
      intro z hz
      have hz' : z ∈ Metric.ball (0:ℂ) r :=
        Metric.closedBall_subset_ball (by rw [habs]; exact hs.2) hz
      rw [hGdef]
      exact ((analyticAt_const.mul (hfa z hz')).add analyticAt_const).div analyticAt_const
        (by exact_mod_cast hDpos.ne')
    have hsph : Metric.sphere (0:ℂ) s ⊆ Metric.closedBall 0 r := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [mem_closedBall_zero_iff]
      linarith [hs.2]
    have hGint : CircleIntegrable (fun z => Real.log ‖G z‖) 0 s :=
      MeromorphicOn.circleIntegrable_log_norm
        ((hGa.mono Metric.sphere_subset_closedBall).meromorphicOn)
    have hFint : CircleIntegrable F 0 s := ContinuousOn.circleIntegrable hs0.le (hfc.mono hsph)
    have hKint : CircleIntegrable (fun z => (2:ℝ)⁻¹ * (F z - Real.log η)) 0 s :=
      ContinuousOn.circleIntegrable hs0.le
        (continuousOn_const.mul ((hfc.mono hsph).sub continuousOn_const))
    have hmono := Real.circleAverage_mono hGint hKint (fun z _ => hpt z)
    have havg : Real.circleAverage (fun z => (2:ℝ)⁻¹ * (F z - Real.log η)) 0 s
        = (2:ℝ)⁻¹ * (Real.circleAverage F 0 s - Real.log η) := by
      have e : (fun z => (2:ℝ)⁻¹ * (F z - Real.log η))
          = fun z => (2:ℝ)⁻¹ • (F z - Real.log η) := by
        funext z; rw [smul_eq_mul]
      rw [e, Real.circleAverage_fun_smul,
        Real.circleAverage_fun_sub hFint (ContinuousOn.circleIntegrable hs0.le continuousOn_const),
        Real.circleAverage_const, smul_eq_mul]
    have hJ := jensen_log_norm_le_circleAverage hs0 hGa hG0ne
    rw [havg] at hmono
    linarith
  have hcont : ContinuousOn (Real.circleAverage F 0) (Set.Icc 0 r) := by
    refine Real.ContinuousOn.circleAverage (c := 0) (s := Set.Icc 0 r) (hfc.mono ?_) (fun x hx => hx.1)
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sub_zero] at hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hlim : Real.log A ≤ Real.circleAverage F 0 r := by
    have ht : Filter.Tendsto (Real.circleAverage F 0) (nhdsWithin r (Set.Iio r))
        (nhds (Real.circleAverage F 0 r)) := by
      apply (hcont r ⟨hr.le, le_rfl⟩).mono_left
      rw [nhdsWithin_le_iff]
      exact Filter.mem_of_superset (Ioo_mem_nhdsLT hr) Set.Ioo_subset_Icc_self
    exact ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr) key)
  rw [Real.circleAverage_def, smul_eq_mul] at hlim
  rw [← hA]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h4 := mul_le_mul_of_nonneg_left hlim h2pi.le
  rw [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at h4
  exact h4

theorem two_constants {ρ : ℝ} (hρ : 0 < ρ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (f : ℂ → ℂ) (T L : ℝ),
    0 ≤ T → 0 ≤ L → (∀ z, ‖z‖ ≤ 2 → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ Real.exp L) →
    (∀ z, ‖z‖ ≤ ρ → ‖z‖ ≤ 2 → ‖f z‖ ≤ Real.exp (-T)) → ‖f 1‖ ≤ Real.exp (L - c * T) := by
  rcases le_or_gt 1 ρ with h1 | h1
  · refine ⟨1, one_pos, le_rfl, fun f T L hT hL _ hs => ?_⟩
    calc ‖f 1‖ ≤ Real.exp (-T) := hs 1 (by simpa using h1) (by norm_num)
      _ ≤ Real.exp (L - 1 * T) := Real.exp_le_exp.mpr (by linarith)
  · obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = Real.log ρ := ⟨_, rfl⟩
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = Real.log 2 := ⟨_, rfl⟩
    have hl : l < 0 := by rw [hldef]; exact Real.log_neg hρ h1
    have hu : 0 < u := by rw [hudef]; exact Real.log_pos (by norm_num)
    have hlu : l < u := hl.trans hu
    have hd' : 0 < u - l := by linarith
    refine ⟨u / (u - l), div_pos hu hd', (div_le_one hd').mpr (by linarith), ?_⟩
    intro f T L hT hL hb hs
    have hexp : ∀ w : ℂ, w ∈ Complex.HadamardThreeLines.verticalClosedStrip l u →
        ‖Complex.exp w‖ ≤ 2 := by
      intro w hw
      have hw' := Set.mem_Icc.mp (Set.mem_preimage.mp hw)
      rw [Complex.norm_exp]
      calc Real.exp w.re ≤ Real.exp u := Real.exp_le_exp.mpr hw'.2
        _ = 2 := by rw [hudef]; exact Real.exp_log (by norm_num)
    have hdiff : DifferentiableOn ℂ (fun w => f (Complex.exp w))
        (Complex.HadamardThreeLines.verticalClosedStrip l u) := by
      intro w hw
      exact ((hb _ (hexp w hw)).1.comp w
        (Complex.differentiable_exp.differentiableAt)).differentiableWithinAt
    have hclos : closure (Complex.HadamardThreeLines.verticalStrip l u)
        ⊆ Complex.HadamardThreeLines.verticalClosedStrip l u :=
      closure_minimal (fun w hw => Set.mem_preimage.mpr (Set.mem_Icc.mpr
        ⟨(Set.mem_Ioo.mp (Set.mem_preimage.mp hw)).1.le,
          (Set.mem_Ioo.mp (Set.mem_preimage.mp hw)).2.le⟩))
        (isClosed_Icc.preimage Complex.continuous_re)
    have hd := (hdiff.mono hclos).diffContOnCl
    have hB : BddAbove ((norm ∘ fun w => f (Complex.exp w)) ''
        Complex.HadamardThreeLines.verticalClosedStrip l u) := by
      refine ⟨Real.exp L, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (hb _ (hexp w hw)).2
    have h0 : (0:ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip l u :=
      Set.mem_preimage.mpr (Set.mem_Icc.mpr ⟨by rw [Complex.zero_re]; exact hl.le,
        by rw [Complex.zero_re]; exact hu.le⟩)
    have ha : ∀ w ∈ Complex.re ⁻¹' {l}, ‖f (Complex.exp w)‖ ≤ Real.exp (-T) := by
      intro w hw
      have hre : w.re = l := hw
      have hn : ‖Complex.exp w‖ = ρ := by rw [Complex.norm_exp, hre, hldef, Real.exp_log hρ]
      exact hs _ hn.le (by rw [hn]; linarith)
    have hb' : ∀ w ∈ Complex.re ⁻¹' {u}, ‖f (Complex.exp w)‖ ≤ Real.exp L := by
      intro w hw
      have hre : w.re = u := hw
      exact (hb _ (by rw [Complex.norm_exp, hre, hudef, Real.exp_log (by norm_num)])).2
    have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := fun w => f (Complex.exp w)) hlu h0 hd hB ha hb'
    simp only [Complex.zero_re, Complex.exp_zero] at key
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at key
    refine key.trans (Real.exp_le_exp.mpr ?_)
    have e2 : 1 - (0 - l) / (u - l) = u / (u - l) := by field_simp; ring
    have e3 : (0 - l) / (u - l) ≤ 1 := (div_le_one hd').mpr (by linarith)
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left e3 hL]

end MumfordTateTateForms
