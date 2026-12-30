import Mathlib

noncomputable section
namespace AbcNumberFields.Torelli.TaylorSeries
open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

private theorem iteratedDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U)
    (h : ∀ n : ℕ, ContDiffOn ℂ n f U) (x v : E) (n : ℕ) :
    ∀ t : ℂ, x + t • v ∈ U →
      iteratedDeriv n (fun s : ℂ => f (x + s • v)) t = iteratedFDeriv ℂ n f (x + t • v) (fun _ => v) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hS : IsOpen {s : ℂ | x + s • v ∈ U} :=
      hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have heq : iteratedDeriv n (fun s : ℂ => f (x + s • v)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℂ n f (x + s • v) (fun _ => v) :=
      Filter.eventually_of_mem (hS.mem_nhds ht) fun s hs => ih s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hG : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) (x + t • v) :=
      ((h (n + 1)).contDiffAt (hU.mem_nhds ht)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self n)
    have hline : HasDerivAt (fun s : ℂ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 := hG.hasFDerivAt.comp_hasDerivAt t hline
    have h2 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => v)).hasFDerivAt.comp_hasDerivAt t h1
    rw [show (fun s : ℂ => iteratedFDeriv ℂ n f (x + s • v) (fun _ => v)) =
      ⇑(ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => v)) ∘
        iteratedFDeriv ℂ n f ∘ fun s => x + s • v from rfl, h2.deriv, iteratedFDeriv_succ_apply_left]
    rfl

private theorem norm_iteratedFDeriv_le {f : E → F} {U : Set E} (hU : IsOpen U)
    (h : ∀ n : ℕ, ContDiffOn ℂ n f U) {B : Set E} (hB : B ⊆ U) {M : ℝ}
    (hM : ∀ z ∈ B, ‖f z‖ ≤ M) (k : ℕ) :
    ∀ y : E, ∀ s : ℝ, 0 < s → closedBall y (k * s) ⊆ B → ‖iteratedFDeriv ℂ k f y‖ ≤ M / s ^ k := by
  induction k with
  | zero =>
    intro y s hs hy
    simpa using hM y (hy (mem_closedBall_self (by simp)))
  | succ k ih =>
    intro y s hs hy
    have hyB : y ∈ B := hy (mem_closedBall_self (by positivity))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y hyB)
    rw [← norm_fderiv_iteratedFDeriv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set ρ := s / ‖u‖ with hρ
    have hρ0 : 0 < ρ := div_pos hs hu'
    have hmem : ∀ t : ℂ, ‖t‖ ≤ ρ → closedBall (y + t • u) (k * s) ⊆ B := by
      intro t ht
      refine (closedBall_subset_closedBall' ?_).trans hy
      rw [dist_self_add_left, norm_smul]
      have : ‖t‖ * ‖u‖ ≤ s := by rw [hρ, le_div_iff₀ hu'] at ht; exact ht
      push_cast; nlinarith
    have hdiff : ∀ t : ℂ, ‖t‖ ≤ ρ → DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (y + t • u) := by
      intro t ht
      have hz : y + t • u ∈ U := hB (hmem t ht (mem_closedBall_self (by positivity)))
      exact ((h (k + 1)).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    have hline : ∀ t : ℂ, HasDerivAt (fun s : ℂ => y + s • u) u t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    have hder : deriv (fun t : ℂ => iteratedFDeriv ℂ k f (y + t • u)) 0 =
        fderiv ℂ (iteratedFDeriv ℂ k f) y u := by
      have := (hdiff 0 (by simp; positivity)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hline 0)
      simp only [zero_smul, add_zero] at this
      exact this.deriv
    have hcl : DiffContOnCl ℂ (fun t : ℂ => iteratedFDeriv ℂ k f (y + t • u)) (ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hρ0.ne']
      intro t ht
      rw [mem_closedBall, dist_zero_right] at ht
      exact ((hdiff t ht).hasFDerivAt.comp_hasDerivAt t (hline t)).differentiableAt.differentiableWithinAt
    have hbd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hcl fun t ht => by
      rw [mem_sphere, dist_zero_right] at ht
      exact ih (y + t • u) s hs (hmem t ht.le)
    rw [hder] at hbd
    calc ‖fderiv ℂ (iteratedFDeriv ℂ k f) y u‖ ≤ M / s ^ k / ρ := hbd
      _ = M / s ^ (k + 1) * ‖u‖ := by rw [hρ]; field_simp; ring

theorem analyticOnNhd_of_contDiffOn [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (h : ∀ n : ℕ, ContDiffOn ℂ n f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  have hcont : ContinuousAt f x := (h 0).continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hcont 1 one_pos
  set r := min ε δ / 4 with hr_def
  have hr : 0 < r := by positivity
  have hrε : 2 * r < ε := by
    have := min_le_left ε δ; rw [hr_def]; linarith
  have hrδ : 2 * r < δ := by
    have := min_le_right ε δ; rw [hr_def]; linarith
  set B := closedBall x (2 * r)
  have hBU : B ⊆ U := (closedBall_subset_ball hrε).trans hεU
  set M := ‖f x‖ + 1
  have hM : ∀ z ∈ B, ‖f z‖ ≤ M := by
    intro z hz
    have h1 := hδf (lt_of_le_of_lt (mem_closedBall.mp hz) hrδ)
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f z) (f x)]
  have hbound : ∀ n : ℕ, ‖iteratedFDeriv ℂ n f x‖ ≤ M * n ^ n / (2 * r) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using norm_iteratedFDeriv_le hU h hBU hM 0 x 1 one_pos
        (by
          intro z hz
          have hz' : z = x := by simpa using hz
          subst hz'
          exact mem_closedBall_self (by positivity))
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have := norm_iteratedFDeriv_le hU h hBU hM n x (2 * r / n) (by positivity)
        (by rw [mul_div_cancel₀ _ hn'.ne'])
      calc ‖iteratedFDeriv ℂ n f x‖ ≤ M / (2 * r / n) ^ n := this
        _ = M * n ^ n / (2 * r) ^ n := by rw [div_pow]; field_simp
  set p : FormalMultilinearSeries ℂ E F := fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f x
  set ρ : ℝ≥0 := (r / 2).toNNReal
  have hρ : (ρ : ℝ) = r / 2 := Real.coe_toNNReal _ (by positivity)
  refine ⟨p, ρ, ?_, ?_, ?_⟩
  · refine p.le_radius_of_bound M fun n => ?_
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have hp : ‖p n‖ = (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ := by
      simp [p, norm_smul]
    have hexp : (n : ℝ) ^ n / n.factorial ≤ 4 ^ n := by
      calc (n : ℝ) ^ n / n.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp _ (by positivity) n
        _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ 4 ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) n
    have hM0 : 0 ≤ M := by positivity
    rw [hρ, hp]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * (r / 2) ^ n
        ≤ (n.factorial : ℝ)⁻¹ * (M * n ^ n / (2 * r) ^ n) * (r / 2) ^ n := by
          gcongr; exact hbound n
      _ = M * ((n : ℝ) ^ n / n.factorial) / 4 ^ n := by
          rw [show (r / 2) ^ n = (2 * r) ^ n / 4 ^ n by rw [← div_pow]; congr 1; ring]
          field_simp
      _ ≤ M * 4 ^ n / 4 ^ n := by gcongr
      _ = M := by field_simp
  · exact ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr (by positivity))
  · intro y hy
    have hy' : ‖y‖ < r / 2 := by
      rw [← hρ]; simpa [Metric.mem_eball, edist_zero_right, enorm_lt_coe] using hy
    have hline : ∀ t : ℂ, t ∈ ball (0 : ℂ) 2 → x + t • y ∈ U := by
      intro t ht
      apply hεU
      rw [mem_ball, dist_self_add_left, norm_smul]
      rw [mem_ball, dist_zero_right] at ht
      nlinarith [norm_nonneg y, norm_nonneg t]
    have hdiff : DifferentiableOn ℂ (fun t : ℂ => f (x + t • y)) (ball 0 2) := by
      intro t ht
      have hfd : DifferentiableAt ℂ f (x + t • y) :=
        ((h 1).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hline t ht))
      exact (hfd.comp t ((differentiableAt_const _).add (differentiableAt_id.smul_const y))).differentiableWithinAt
    have hs := Complex.hasSum_taylorSeries_on_ball hdiff (z := 1) (by simp)
    simp only [sub_zero, one_pow, one_smul, one_smul] at hs
    convert hs using 1
    · funext n
      rw [iteratedDeriv_line hU h x y n 0 (by simpa using hx)]
      simp [p]

end AbcNumberFields.Torelli.TaylorSeries
