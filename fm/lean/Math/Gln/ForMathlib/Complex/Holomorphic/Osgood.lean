import Gln.ForMathlib.Complex.Holomorphic.Montel
later_mathlib

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat NNReal

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {M : ℝ} {U : Set E}

theorem exists_ball_norm_le (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) :
    ∃ r > 0, ∃ M, DifferentiableOn ℂ f (ball c r) ∧ ∀ z ∈ ball c r, ‖f z‖ ≤ M := by
  obtain ⟨r, hr, near⟩ := eventually_nhds_iff_ball.1
    (hf.and (hf.self_of_nhds.continuousAt.norm.eventually_le_const (lt_add_one _)))
  exact ⟨r, hr, _, (near · · |>.1.differentiableWithinAt), (near · · |>.2)⟩

variable [FiniteDimensional ℂ E] [CompleteSpace F]

theorem differentiableAt_fderiv_apply (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) (v : E) :
    DifferentiableAt ℂ (fderiv ℂ f · v) c := by
  obtain ⟨r, hr, M, holomorphic, le⟩ := exists_ball_norm_le hf
  let q (t : ℂ) (y) := t⁻¹ • (f (y + t • v) - f y)
  have small : ∀ᶠ t : ℂ in 𝓝 0, ‖t • v‖ < r / 2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  have family : IsLocallyBoundedFamily q (𝓝[≠] 0) {c} := by
    refine forall_eq.2 ⟨_, ball_mem_nhds c (half_pos hr), 2 * M / (r / 2) * ‖v‖, ?_⟩
    filter_upwards [nhdsWithin_le_nhds small, self_mem_nhdsWithin] with t small (ne : t ≠ 0)
    have shifted : DifferentiableOn ℂ (fun y ↦ f (y + t • v)) (ball c (r / 2)) :=
      holomorphic.comp (by fun_prop) fun y hy ↦ ball_half_subset y hy (by simpa)
    have half := holomorphic.mono (ball_half_subset c (by simpa))
    refine ⟨(shifted.sub half).const_smul _, fun y hy ↦ ?_⟩
    have inside := ball_half_subset y hy
    have schwarz : ‖f (y + t • v) - f y‖ ≤ 2 * M / (r / 2) * ‖y + t • v - y‖ :=
      norm_sub_le_of_forall_mem_ball_norm_le (holomorphic.mono inside)
        (fun z hz ↦ le z (inside hz)) (by simpa)
    grw [norm_smul, schwarz]
    simp [norm_smul, field]
  have lim : ∀ᶠ z in 𝓝 c, Tendsto (q · z) (𝓝[≠] 0) (𝓝 (fderiv ℂ f z v)) :=
    hf.mono fun z hz ↦ (hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  exact (family.differentiableAt_of_tendsto rfl lim).1

theorem contDiffAt_of_eventually_differentiableAt
    (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) (n : ℕ) :
    ContDiffAt ℂ n f c := by
  induction n generalizing f with
  | zero => exact contDiffAt_zero.2 ⟨_, hf, fun z hz ↦ hz.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    have partials (v) : ContDiffAt ℂ n (fderiv ℂ f · v) c :=
      ih (hf.eventually_nhds.mono fun z hz ↦ differentiableAt_fderiv_apply hz v)
    exact contDiffAt_succ_iff_hasFDerivAt.2
      ⟨fderiv ℂ f, ⟨_, hf, fun z hz ↦ hz.hasFDerivAt⟩, contDiffWithinAt_clm_apply.2 partials⟩

theorem iteratedDeriv_comp_line {y : E} {t : ℂ}
    (hf : ∀ᶠ z in 𝓝 (c + t • y), DifferentiableAt ℂ f z) (n : ℕ) :
    iteratedDeriv n (f <| c + · • y) t = iteratedFDeriv ℂ n f (c + t • y) fun _ ↦ y := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have near := (by fun_prop : ContinuousAt (c + · • y) t).eventually hf.eventually_nhds
    rw [iteratedDeriv_succ, EventuallyEq.deriv_eq (near.mono fun _ ↦ ih)]
    exact (contDiffAt_of_eventually_differentiableAt hf (n + 1)).deriv_fderiv_add_smul

theorem norm_iteratedFDeriv_le {R δ : ℝ} (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M)
    (hδ : 0 < δ) (n : ℕ) {z : E} (hz : dist z c + n * δ < R) :
      ‖iteratedFDeriv ℂ n f z‖ ≤ M / δ ^ n := by
  induction n generalizing z with
  | zero => simpa using hM z (by simpa using hz)
  | succ n ih =>
    have inside {y} (hy : y ∈ ball z δ) : dist y c + n * δ < R := by
      grind [dist_triangle y z c, mem_ball]
    have holomorphic : DifferentiableOn ℂ (iteratedFDeriv ℂ n f) (ball z δ) := fun y hy ↦ by
      have smooth := contDiffAt_of_eventually_differentiableAt
        (hf.eventually_differentiableAt (isOpen_ball.mem_nhds ((inside hy).trans_le' (by bound))))
      exact ((smooth (n + 1)).differentiableAt_iteratedFDeriv
        (mod_cast n.lt_add_one)).differentiableWithinAt
    calc _ = ‖fderiv ℂ (iteratedFDeriv ℂ n f) z‖ := norm_fderiv_iteratedFDeriv.symm
      _ ≤ M / δ ^ n / δ :=
        norm_fderiv_le_of_forall_mem_ball_norm_le hδ holomorphic fun y hy ↦ ih (inside hy)
      _ = _ := by rw [pow_succ, div_div]

theorem hasFPowerSeriesOnBall_of_norm_le {r : ℝ≥0} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c (3 * r)))
    (hM : ∀ z ∈ ball c (3 * r), ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (fun n ↦ (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f c) c r where
  r_pos := mod_cast hr
  r_le := FormalMultilinearSeries.le_radius_of_bound _ (M * 3) fun n ↦
    have nonneg : 0 ≤ M := (norm_nonneg _).trans (hM c (by simpa))
    calc _ ≤ (n ! : ℝ)⁻¹ * (M / (3 * r / (n + 1)) ^ n) * r ^ n := by
          grw [← norm_iteratedFDeriv_le hf hM (z := c)
            (by positivity) n (by simp [field]), norm_smul]
          simp
      _ = M * ((n + 1) ^ n / n ! / 3 ^ n) := by simp [div_pow, mul_pow, field]
      _ ≤ M * (Real.exp 1 ^ (n + 1) / 3 ^ n) := by
          grw [Real.pow_div_factorial_le_exp _ (by positivity), Real.exp_one_pow, Nat.cast_succ]
      _ ≤ _ := by grw [Real.exp_one_lt_three, pow_succ', mul_div_cancel_right₀ _ (by positivity)]
  hasSum {y} hy := by
    have maps : MapsTo (c + · • y) (ball (0 : ℂ) 3) (ball c (3 * r)) := fun t ht ↦ by
      grw [add_mem_ball_iff_norm, norm_smul, (mem_ball_zero_iff.1 ht).le]
      simpa using hy
    have line : HasSum
        (fun n ↦ (n ! : ℂ)⁻¹ • iteratedDeriv n (f <| c + · • y) (0 : ℂ)) (f (c + y)) := by
      simpa using hasSum_taylorSeries_on_ball (hf.fun_comp (by fun_prop) maps) (z := 1) (by simp)
    have centre :=
      hf.eventually_differentiableAt (isOpen_ball.mem_nhds (maps (mem_ball_self three_pos)))
    simpa [iteratedDeriv_comp_line centre] using line

theorem analyticAt_iff_eventually_differentiableAt :
    AnalyticAt ℂ f c ↔ ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z := by
  refine ⟨fun h ↦ h.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt, fun h ↦ ?_⟩
  obtain ⟨r, hr, M, hf, hM⟩ := exists_ball_norm_le h
  lift r to ℝ≥0 using hr.le
  rw [← mul_div_cancel₀ r three_ne_zero] at hf hM
  exact (hasFPowerSeriesOnBall_of_norm_le (r := r / 3) (by simpa) hf hM).analyticAt

theorem _root_.DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) : AnalyticOnNhd ℂ f U := fun _ hc ↦
  analyticAt_iff_eventually_differentiableAt.2 (hf.eventually_differentiableAt (hU.mem_nhds hc))

theorem _root_.Differentiable.analyticAt_of_finiteDimensional (hf : Differentiable ℂ f) (z : E) :
    AnalyticAt ℂ f z :=
  analyticAt_iff_eventually_differentiableAt.2 (.of_forall hf)

theorem analyticAt_intervalIntegral {γ : ℝ → ℂ} (hγ : Continuous γ) {f : E × ℂ → F} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, AnalyticAt ℂ f (c, γ t)) :
    AnalyticAt ℂ (fun z ↦ ∫ t in a..b, f (z, γ t)) c := by
  set K := uIcc a b
  let V := {z | ∀ t ∈ K, AnalyticAt ℂ f (z, γ t)}
  have pair : Continuous (Prod.map id γ : E × ℝ → _) := by fun_prop
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun z hz ↦
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      pair.continuousAt.eventually (hz t ht).eventually_analyticAt
  have maps (q : E × ℝ) (hq : q ∈ V ×ˢ K) : AnalyticAt ℂ f (q.1, γ q.2) := hq.1 q.2 hq.2
  let g' (q : E × ℝ) := (fderiv ℂ f (q.1, γ q.2)).comp (.inl ℂ E _)
  have slope (q) (hq : q ∈ V ×ˢ K) : ContinuousAt g' q :=
    ((maps q hq).fderiv.continuousAt.comp (f := fun q : E × ℝ ↦ (q.1, γ q.2))
      pair.continuousAt).clm_comp continuousAt_const
  have value (z) (hz : z ∈ V) : ContinuousOn (fun t ↦ f (z, γ t)) K := fun t ht ↦
    ((hz t ht).continuousAt.comp (f := fun t ↦ (z, γ t))
      (pair.comp (.prodMk_right z)).continuousAt).continuousWithinAt
  refine analyticAt_iff_eventually_differentiableAt.2
    (eventually_of_mem (hV.mem_nhds hf) fun z hz ↦ ?_)
  have line : ContinuousOn (fun t ↦ g' (z, t)) K := fun t ht ↦
    ((slope (z, t) ⟨hz, ht⟩).comp (f := fun t ↦ (z, t)) (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn line
  have bound : ∀ᶠ w in 𝓝 z, ∀ t ∈ K, ‖g' (w, t)‖ < C + 1 :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      (slope (z, t) ⟨hz, ht⟩).norm.eventually (gt_mem_nhds ((hC t ht).trans_lt (lt_add_one C)))
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w t ↦ f (w, γ t)) (F' := fun w t ↦ g' (w, t)) (bound := fun _ ↦ C + 1)
    (inter_mem (hV.mem_nhds hz) bound)
    (eventually_of_mem (hV.mem_nhds hz) fun w hw ↦ (value w hw).intervalIntegrable.def'.1)
    (value z hz).intervalIntegrable line.intervalIntegrable.def'.1
    (.of_forall fun t ht w hw ↦ (hw.2 t (uIoc_subset_uIcc ht)).le) intervalIntegrable_const
    (.of_forall fun t ht w hw ↦ (hw.1 t (uIoc_subset_uIcc ht)).differentiableAt.hasFDerivAt.comp w
      (hasFDerivAt_prodMk_left w (γ t)))).differentiableAt

end SeveralVariables
