import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
open MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace EntireFamilies
variable {Y : Type} [TopologicalSpace Y]

theorem tube {E : Y → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (y₀ : Y)
    (hE : ∀ z ∈ K, ContinuousAt (Function.uncurry E) (y₀, z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ z ∈ K, ‖E y z - E y₀ z‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  have h1 := (hE z hz).eventually (ball_mem_nhds (Function.uncurry E (y₀, z)) (half_pos hε))
  have h2 : ContinuousAt (fun p : Y × ℂ => Function.uncurry E (y₀, p.2)) (y₀, z) :=
    ContinuousAt.comp (g := Function.uncurry E) (f := fun p : Y × ℂ => (y₀, p.2)) (x := (y₀, z)) (hE z hz)
      (continuousAt_const.prodMk continuousAt_snd)
  have h3 := h2.eventually (ball_mem_nhds (Function.uncurry E (y₀, z)) (half_pos hε))
  filter_upwards [h1, h3] with p hp1 hp2
  have a1 : ‖E p.1 p.2 - E y₀ z‖ < ε / 2 := by
    have h := hp1
    rw [dist_eq_norm] at h
    exact h
  have a2 : ‖E y₀ p.2 - E y₀ z‖ < ε / 2 := by simpa [dist_eq_norm] using hp2
  have : ‖E p.1 p.2 - E y₀ p.2‖ ≤ ‖E p.1 p.2 - E y₀ z‖ + ‖E y₀ p.2 - E y₀ z‖ := by
    calc ‖E p.1 p.2 - E y₀ p.2‖ = ‖(E p.1 p.2 - E y₀ z) - (E y₀ p.2 - E y₀ z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

theorem fam_deriv {E : Y → ℂ → ℂ} (hc : Continuous (Function.uncurry E)) (hd : ∀ y, Differentiable ℂ (E y)) :
    Continuous (Function.uncurry fun y => deriv (E y)) := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨y₀, s₀⟩ := p₀
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have ht := tube (isCompact_closedBall s₀ 2) y₀ (fun z _ => hc.continuousAt) (half_pos hε)
  have h2 := ((hd y₀).deriv.continuous.continuousAt (x := s₀)).eventually (ball_mem_nhds (deriv (E y₀) s₀) (half_pos hε))
  have h3 : ∀ᶠ s in 𝓝 s₀, s ∈ ball s₀ 1 := ball_mem_nhds s₀ one_pos
  rw [nhds_prod_eq]
  filter_upwards [ht.prod_mk (h2.and h3)] with p hp
  obtain ⟨hy, hs, hs1⟩ := hp
  have hC : ‖deriv (fun z => E p.1 z - E y₀ z) p.2‖ ≤ (ε / 2) / 1 := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos ((hd p.1).sub (hd y₀)).diffContOnCl fun z hz => ?_
    refine (hy z ?_).le
    rw [mem_closedBall]
    rw [mem_sphere] at hz
    rw [mem_ball] at hs1
    linarith [dist_triangle z p.2 s₀]
  have eD : deriv (fun z => E p.1 z - E y₀ z) p.2 = deriv (E p.1) p.2 - deriv (E y₀) p.2 :=
    (((hd p.1) p.2).hasDerivAt.sub ((hd y₀) p.2).hasDerivAt).deriv
  rw [eD, div_one] at hC
  have hs' : ‖deriv (E y₀) p.2 - deriv (E y₀) s₀‖ < ε / 2 := by simpa [dist_eq_norm] using hs
  show dist (deriv (E p.1) p.2) (deriv (E y₀) s₀) < ε
  rw [dist_eq_norm]
  calc ‖deriv (E p.1) p.2 - deriv (E y₀) s₀‖ = ‖(deriv (E p.1) p.2 - deriv (E y₀) p.2) + (deriv (E y₀) p.2 - deriv (E y₀) s₀)‖ := by
        ring_nf
    _ ≤ ‖deriv (E p.1) p.2 - deriv (E y₀) p.2‖ + ‖deriv (E y₀) p.2 - deriv (E y₀) s₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

theorem fam_iter {E : Y → ℂ → ℂ} (hc : Continuous (Function.uncurry E)) (hd : ∀ y, Differentiable ℂ (E y)) :
    ∀ r : ℕ, Continuous (Function.uncurry fun y => deriv^[r] (E y)) ∧ ∀ y, Differentiable ℂ (deriv^[r] (E y))
  | 0 => ⟨hc, hd⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := fam_iter hc hd r
    refine ⟨?_, fun y => ?_⟩
    · simpa only [Function.iterate_succ_apply'] using fam_deriv h1 h2
    · rw [Function.iterate_succ_apply']; exact (h2 y).deriv

theorem co_eq (r : ℕ) (s₀ : ℂ) (E : ℂ → ℂ) : co r s₀ E = deriv^[r] E s₀ := by
  rw [co, iteratedDeriv_eq_iterate]

theorem co_cont {E : Y → ℂ → ℂ} (hc : Continuous (Function.uncurry E)) (hd : ∀ y, Differentiable ℂ (E y)) (r : ℕ) (s₀ : ℂ) :
    Continuous fun y => co r s₀ (E y) := by
  simp only [co_eq]
  exact (fam_iter hc hd r).1.comp (continuous_id.prodMk continuous_const)

section int
variable [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]

theorem hol_gen (ν : Measure Y) {E : Y → ℂ → ℂ} (hc : Continuous (Function.uncurry E)) (hd : ∀ y, Differentiable ℂ (E y))
    {κ : Y → ℂ} (hκ : Continuous κ) (hi : Integrable κ ν) {K : Set Y} (hK : IsCompact K)
    (hs : ∀ᵐ y ∂ν, κ y ≠ 0 → y ∈ K) (s : ℂ) :
    HasDerivAt (fun s => ∫ y, κ y * E y s ∂ν) (∫ y, κ y * deriv (E y) s ∂ν) s := by
  have hcd := fam_deriv hc hd
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall s 1)).exists_bound_of_continuousOn hcd.continuousOn
  obtain ⟨M0, hM0⟩ := (hK.prod (isCompact_closedBall s 1)).exists_bound_of_continuousOn hc.continuousOn
  have meas : ∀ z, AEStronglyMeasurable (fun y => κ y * E y z) ν := fun z =>
    (hκ.mul (hc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z y => κ y * E y z)
    (F' := fun z y => κ y * deriv (E y) z) (bound := fun y => ‖κ y‖ * max M 0) (ball_mem_nhds s one_pos)
    (.of_forall fun z => meas z) ?_ ?_ ?_ ?_ ?_).2
  · refine (hi.norm.mul_const (max M0 0)).mono' (meas s) ?_
    filter_upwards [hs] with y hy
    by_cases h0 : κ y = 0
    · simp [h0]
    · rw [norm_mul]
      gcongr
      exact (hM0 (y, s) ⟨hy h0, mem_closedBall_self zero_le_one⟩).trans (le_max_left _ _)
  · exact (hκ.mul (hcd.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · filter_upwards [hs] with y hy z hz
    by_cases h0 : κ y = 0
    · simp [h0]
    · rw [norm_mul]
      gcongr
      exact (hM (y, z) ⟨hy h0, ball_subset_closedBall hz⟩).trans (le_max_left _ _)
  · exact hi.norm.mul_const _
  · exact .of_forall fun y z _ => ((hd y z).hasDerivAt).const_mul (κ y)

theorem int_co (ν : Measure Y) {κ : Y → ℂ} (hκ : Continuous κ) (hi : Integrable κ ν) {K : Set Y} (hK : IsCompact K)
    (hs : ∀ᵐ y ∂ν, κ y ≠ 0 → y ∈ K) :
    ∀ (r : ℕ) (E : Y → ℂ → ℂ), Continuous (Function.uncurry E) → (∀ y, Differentiable ℂ (E y)) →
      Differentiable ℂ (fun s => ∫ y, κ y * E y s ∂ν) ∧
        ∀ s₀, co r s₀ (fun s => ∫ y, κ y * E y s ∂ν) = ∫ y, κ y * co r s₀ (E y) ∂ν
  | 0, E, hc, hd => ⟨fun s => (hol_gen ν hc hd hκ hi hK hs s).differentiableAt, fun s₀ => by simp [co]⟩
  | r + 1, E, hc, hd => by
    have hD : deriv (fun s => ∫ y, κ y * E y s ∂ν) = fun s => ∫ y, κ y * deriv (E y) s ∂ν :=
      funext fun s => (hol_gen ν hc hd hκ hi hK hs s).deriv
    refine ⟨fun s => (hol_gen ν hc hd hκ hi hK hs s).differentiableAt, fun s₀ => ?_⟩
    have ih := (int_co ν hκ hi hK hs r (fun y => deriv (E y)) (fam_deriv hc hd) fun y => (hd y).deriv).2 s₀
    simp only [co, iteratedDeriv_succ'] at ih ⊢
    rw [hD, ih]
end int

theorem bump [MeasurableSpace Y] [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (lam : Y → ℂ) (y₀ : Y) (hl : Continuous lam) (h0 : lam y₀ ≠ 0) :
    ∃ U ∈ 𝓝 y₀, ∀ φ : Y → ℂ, Continuous φ → HasCompactSupport φ → (∀ y, ∃ r : ℝ, 0 ≤ r ∧ φ y = r) →
      (∀ y, φ y ≠ 0 → y ∈ U) → φ y₀ ≠ 0 → ∫ y, φ y * lam y ∂ν ≠ 0 := by
  have hl0 : 0 < ‖lam y₀‖ := norm_pos_iff.2 h0
  refine ⟨{y | ‖lam y - lam y₀‖ < ‖lam y₀‖ / 2}, ?_, fun φ hφ hφc hφr hφU hφ0 => ?_⟩
  · exact (isOpen_lt (continuous_norm.comp (hl.sub continuous_const)) continuous_const).mem_nhds (by simpa using half_pos hl0)
  set φr : Y → ℝ := fun y => (φ y).re with hφr_def
  have eφ : ∀ y, φ y = (φr y : ℂ) := fun y => by
    obtain ⟨r, -, e⟩ := hφr y
    simp [hφr_def, e]
  have φr0 : ∀ y, 0 ≤ φr y := fun y => by
    obtain ⟨r, hr, e⟩ := hφr y
    simp [hφr_def, e, hr]
  have hφrc : Continuous φr := Complex.continuous_re.comp hφ
  have hφrs : HasCompactSupport φr := hφc.comp_left Complex.zero_re
  have pos : 0 < ∫ y, φr y ∂ν := hφrc.integral_pos_of_hasCompactSupport_nonneg_nonzero hφrs φr0
    (fun e => hφ0 (by rw [eφ, e]; simp))
  have i1 : Integrable (fun y => φ y * lam y₀) ν := (hφ.mul continuous_const).integrable_of_hasCompactSupport (hφc.mul_right)
  have i2 : Integrable (fun y => φ y * (lam y - lam y₀)) ν :=
    (hφ.mul (hl.sub continuous_const)).integrable_of_hasCompactSupport (hφc.mul_right)
  have e1 : ∫ y, φ y * lam y ∂ν = ((∫ y, φr y ∂ν : ℝ) : ℂ) * lam y₀ + ∫ y, φ y * (lam y - lam y₀) ∂ν := by
    have e2 : ((∫ y, φr y ∂ν : ℝ) : ℂ) * lam y₀ = ∫ y, φ y * lam y₀ ∂ν := by
      rw [← integral_complex_ofReal, ← integral_mul_const]
      exact integral_congr_ae (.of_forall fun y => by simp only [eφ y])
    rw [e2, ← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  have b1 : ‖∫ y, φ y * (lam y - lam y₀) ∂ν‖ ≤ ‖lam y₀‖ / 2 * ∫ y, φr y ∂ν := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono i2.norm ((hφrc.integrable_of_hasCompactSupport hφrs).const_mul _) fun y => ?_
    by_cases hy : φ y = 0
    · simp only [hy, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (φr0 y)
    · have hU := hφU y hy
      simp only [Set.mem_ofPred_eq] at hU
      rw [norm_mul, eφ y, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (φr0 y)]
      nlinarith [φr0 y]
  intro h
  rw [e1] at h
  have : ‖((∫ y, φr y ∂ν : ℝ) : ℂ) * lam y₀‖ = ‖∫ y, φ y * (lam y - lam y₀) ∂ν‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos] at this
  nlinarith
end EntireFamilies
end FontaineMazurTheory.Z
