import Mathlib

noncomputable section
namespace MumfordTateTateForms.LG

open Metric Complex Real Filter Topology Set Nat

section Aux
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem hasDerivAt_along_complex_line {g : E → G} {y v : E} {t : ℂ} (h : DifferentiableAt ℂ g (y + t • v)) :
    HasDerivAt (fun s : ℂ => g (y + s • v)) (fderiv ℂ g (y + t • v) v) t := by
  have hl : HasDerivAt (fun s : ℂ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  exact h.hasFDerivAt.comp_hasDerivAt t hl

theorem cauchy_norm_fderiv_le_div {g : E → G} {V : Set E} (hV : IsOpen V) (hg : DifferentiableOn ℂ g V)
    {y : E} {ρ M : ℝ} (hρ : 0 < ρ) (hsub : closedBall y ρ ⊆ V)
    (hM : ∀ z ∈ closedBall y ρ, ‖g z‖ ≤ M) : ‖fderiv ℂ g y‖ ≤ M / ρ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self hρ.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hρ.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set R := ρ / ‖v‖ with hR
  have hRpos : 0 < R := div_pos hρ hvpos
  have hmem : ∀ t : ℂ, ‖t‖ ≤ R → y + t • v ∈ closedBall y ρ := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = ρ := by rw [hR]; field_simp
  have hd : DiffContOnCl ℂ (fun s : ℂ => g (y + s • v)) (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hRpos.ne']
    intro t ht
    have ht' : ‖t‖ ≤ R := by simpa using ht
    exact (hasDerivAt_along_complex_line ((hg (y + t • v) (hsub (hmem t ht'))).differentiableAt
      (hV.mem_nhds (hsub (hmem t ht'))))).differentiableAt.differentiableWithinAt
  have hC : ∀ z ∈ sphere (0:ℂ) R, ‖g (y + z • v)‖ ≤ M := by
    intro z hz
    have : ‖z‖ = R := by simpa using hz
    exact hM _ (hmem z this.le)
  have key := norm_deriv_le_of_forall_mem_sphere_norm_le hRpos hd hC
  have h0 : DifferentiableAt ℂ g (y + (0:ℂ) • v) := by
    have hy : y + (0:ℂ) • v ∈ V := by simpa using hsub (mem_closedBall_self hρ.le)
    exact (hg _ hy).differentiableAt (hV.mem_nhds hy)
  have hder : deriv (fun s : ℂ => g (y + s • v)) 0 = fderiv ℂ g y v := by
    simpa using (hasDerivAt_along_complex_line h0).deriv
  rw [hder] at key
  calc ‖fderiv ℂ g y v‖ ≤ M / R := key
    _ = M / ρ * ‖v‖ := by rw [hR]; field_simp

theorem fderiv_apply_eq_circleIntegral [CompleteSpace G] {g : E → G} {V : Set E} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) {z v : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ w : ℂ, ‖w‖ ≤ ρ → z + w • v ∈ V) :
    fderiv ℂ g z v = (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), ((w - 0) ^ 2)⁻¹ • g (z + w • v) := by
  have hT : IsOpen {w : ℂ | z + w • v ∈ V} := hV.preimage (by fun_prop)
  have hφ : DifferentiableOn ℂ (fun w : ℂ => g (z + w • v)) {w : ℂ | z + w • v ∈ V} :=
    fun w hw => (hasDerivAt_along_complex_line ((hg _ hw).differentiableAt
      (hV.mem_nhds hw))).differentiableAt.differentiableWithinAt
  have hsub : closedBall (0:ℂ) ρ ⊆ {w : ℂ | z + w • v ∈ V} := fun w hw => hz w (by simpa using hw)
  rw [two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hT hsub hφ
    (mem_ball_self hρ)]
  have h0 : DifferentiableAt ℂ g (z + (0:ℂ) • v) := by
    have : z + (0:ℂ) • v ∈ V := hz 0 (by simp [hρ.le])
    exact (hg _ this).differentiableAt (hV.mem_nhds this)
  simpa using (hasDerivAt_along_complex_line h0).deriv.symm

theorem continuousOn_fderiv_of_differentiableOn [FiniteDimensional ℂ E] {g : E → G} {V : Set E} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) : ContinuousOn (fderiv ℂ g) V := by
  haveI := FiniteDimensional.proper_rclike ℂ E
  intro z0 hz0
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z0 hz0
  set ε := r / 3 with hε
  have hεpos : 0 < ε := by positivity
  have hK : closedBall z0 (2 * ε) ⊆ V := (closedBall_subset_ball (by linarith)).trans hrV
  have huc := (isCompact_closedBall z0 (2 * ε)).uniformContinuousOn_of_continuous
    (hg.continuousOn.mono hK)
  rw [Metric.uniformContinuousOn_iff] at huc
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := huc (η * ε / 2) (by positivity)
  refine ⟨min δ ε, lt_min hδ hεpos, fun z hz => ?_⟩
  set d := z - z0 with hd
  have hdn : ‖d‖ < min δ ε := by rwa [dist_eq_norm] at hz
  have hdδ : ‖d‖ < δ := hdn.trans_le (min_le_left _ _)
  have hdε : ‖d‖ < ε := hdn.trans_le (min_le_right _ _)
  have hV' : IsOpen (V ∩ (fun w => w + d) ⁻¹' V) := hV.inter (hV.preimage (by fun_prop))
  have hh : DifferentiableOn ℂ (fun w => g w - g (w + d)) (V ∩ (fun w => w + d) ⁻¹' V) := by
    intro w hw
    have h1 := (hg _ hw.1).differentiableAt (hV.mem_nhds hw.1)
    have h2 := (hg _ hw.2).differentiableAt (hV.mem_nhds hw.2)
    exact (h1.sub (h2.comp w (differentiableAt_id.add_const d))).differentiableWithinAt
  have hmem1 : ∀ w ∈ closedBall z0 ε, w ∈ closedBall z0 (2 * ε) := fun w hw =>
    closedBall_subset_closedBall (by linarith) hw
  have hmem2 : ∀ w ∈ closedBall z0 ε, w + d ∈ closedBall z0 (2 * ε) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w + d - z0‖ = ‖(w - z0) + d‖ := by congr 1; abel
      _ ≤ ‖w - z0‖ + ‖d‖ := norm_add_le _ _
      _ ≤ 2 * ε := by linarith
  have hsub : closedBall z0 ε ⊆ V ∩ (fun w => w + d) ⁻¹' V := fun w hw =>
    ⟨hK (hmem1 w hw), hK (hmem2 w hw)⟩
  have hbd : ∀ w ∈ closedBall z0 ε, ‖g w - g (w + d)‖ ≤ η * ε / 2 := by
    intro w hw
    rw [← dist_eq_norm]
    refine (hδ' w (hmem1 w hw) (w + d) (hmem2 w hw) ?_).le
    rw [dist_eq_norm]
    simpa using hdδ
  have key := cauchy_norm_fderiv_le_div hV' hh hεpos hsub hbd
  have hz0' : z0 ∈ V := hz0
  have hz' : z0 + d ∈ V := hK (hmem2 z0 (mem_closedBall_self hεpos.le))
  have hfd : fderiv ℂ (fun w => g w - g (w + d)) z0 = fderiv ℂ g z0 - fderiv ℂ g z := by
    have h1 := (hg _ hz0').differentiableAt (hV.mem_nhds hz0')
    have h3 : HasFDerivAt (fun w => g w - g (w + d)) (fderiv ℂ g z0 - fderiv ℂ g (z0 + d)) z0 :=
      h1.hasFDerivAt.sub ((hasFDerivAt_comp_add_right d).mpr
        ((hg _ hz').differentiableAt (hV.mem_nhds hz')).hasFDerivAt)
    rw [h3.fderiv]
    congr 2
    rw [hd]; abel
  rw [dist_eq_norm, norm_sub_rev, ← hfd]
  calc _ ≤ η * ε / 2 / ε := key
    _ = η / 2 := by field_simp
    _ < η := by linarith

theorem differentiableAt_fderiv_apply_complex [CompleteSpace G] [FiniteDimensional ℂ E] {g : E → G} {V : Set E}
    (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) {z0 : E} (hz0 : z0 ∈ V) (v : E) :
    DifferentiableAt ℂ (fun z => fderiv ℂ g z v) z0 := by
  haveI := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z0 hz0
  set ρ := r / (4 * (‖v‖ + 1)) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρv : ρ * ‖v‖ ≤ r / 4 := by
    rw [hρ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  have hKV : closedBall z0 (3 * r / 4) ⊆ V := (closedBall_subset_ball (by linarith)).trans hrV
  have hmem : ∀ z ∈ ball z0 (r / 2), ∀ w : ℂ, ‖w‖ ≤ ρ → z + w • v ∈ closedBall z0 (3 * r / 4) := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq_norm]
    have h0 : ‖z + w • v - z0‖ ≤ ‖z - z0‖ + ‖w‖ * ‖v‖ := by
      rw [show z + w • v - z0 = (z - z0) + w • v by abel, ← norm_smul]
      exact norm_add_le _ _
    have h1 : ‖z - z0‖ < r / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have h2 : ‖w‖ * ‖v‖ ≤ ρ * ‖v‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    linarith
  obtain ⟨B, hB⟩ := (isCompact_closedBall z0 (3 * r / 4)).exists_bound_of_continuousOn
    ((continuousOn_fderiv_of_differentiableOn hV hg).mono hKV)
  have hc : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hρpos]
  have hda : (fun θ => deriv (circleMap 0 ρ) θ) = fun θ => circleMap 0 ρ θ * I :=
    funext (deriv_circleMap 0 ρ)
  have hac : Continuous fun θ => deriv (circleMap 0 ρ) θ := by
    rw [hda]; exact (continuous_circleMap 0 ρ).mul continuous_const
  have han : ∀ θ, ‖deriv (circleMap 0 ρ) θ‖ = ρ := fun θ => by
    rw [deriv_circleMap, norm_mul, hc, Complex.norm_I, mul_one]
  have hne : ∀ θ, (circleMap 0 ρ θ - 0) ^ 2 ≠ 0 := fun θ => by
    rw [sub_zero]
    refine pow_ne_zero _ (fun h0 => ?_)
    have := hc θ
    rw [h0, norm_zero] at this
    exact hρpos.ne this
  have hbc : Continuous fun θ => ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ :=
    (((continuous_circleMap 0 ρ).sub continuous_const).pow 2).inv₀ hne
  have hbn : ∀ θ, ‖((circleMap 0 ρ θ - 0) ^ 2)⁻¹‖ = (ρ ^ 2)⁻¹ := fun θ => by
    rw [norm_inv, norm_pow, sub_zero, hc]
  have hcm : ∀ θ, ‖circleMap 0 ρ θ‖ ≤ ρ := fun θ => (hc θ).le
  have hs : ball z0 (r / 2) ∈ 𝓝 z0 := ball_mem_nhds z0 (by linarith)
  have hz0b : z0 ∈ ball z0 (r / 2) := mem_ball_self (by linarith)
  have hgc : ContinuousOn g V := hg.continuousOn
  have hFc : ∀ z ∈ ball z0 (r / 2), Continuous fun θ =>
      deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • g (z + circleMap 0 ρ θ • v) := by
    intro z hz
    have h1 : Continuous fun θ => g (z + circleMap 0 ρ θ • v) :=
      hgc.comp_continuous (by fun_prop) (fun θ => hKV (hmem z hz _ (hcm θ)))
    exact hac.smul (hbc.smul h1)
  have hF'c : Continuous fun θ =>
      deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • fderiv ℂ g (z0 + circleMap 0 ρ θ • v) := by
    have h1 : Continuous fun θ => fderiv ℂ g (z0 + circleMap 0 ρ θ • v) :=
      (continuousOn_fderiv_of_differentiableOn hV hg).comp_continuous (by fun_prop) (fun θ => hKV (hmem z0 hz0b _ (hcm θ)))
    exact hac.smul (hbc.smul h1)
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π)
    (F := fun z θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • g (z + circleMap 0 ρ θ • v))
    (F' := fun z θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • fderiv ℂ g (z + circleMap 0 ρ θ • v))
    (bound := fun _ => ρ * ((ρ ^ 2)⁻¹ * B)) hs
    (Filter.eventually_of_mem hs fun z hz => (hFc z hz).aestronglyMeasurable)
    ((hFc z0 hz0b).intervalIntegrable _ _)
    hF'c.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ z hz => by
      rw [norm_smul, norm_smul, han, hbn]
      gcongr
      exact hB _ (hmem z hz _ (hcm θ)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ z hz => by
      have hp := hKV (hmem z hz _ (hcm θ))
      have h1 : HasFDerivAt (fun z => g (z + circleMap 0 ρ θ • v))
          (fderiv ℂ g (z + circleMap 0 ρ θ • v)) z :=
        (hasFDerivAt_comp_add_right _).mpr ((hg _ hp).differentiableAt (hV.mem_nhds hp)).hasFDerivAt
      exact (h1.const_smul _).const_smul _)
  have heq : (fun z => fderiv ℂ g z v) =ᶠ[𝓝 z0] fun z => (2 * π * I : ℂ)⁻¹ •
      ∫ θ in (0:ℝ)..2 * π, deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ •
        g (z + circleMap 0 ρ θ • v) := by
    filter_upwards [hs] with z hz
    rw [fderiv_apply_eq_circleIntegral hV hg hρpos (fun w hw => hKV (hmem z hz w hw))]
    rfl
  exact (hmain.const_smul _).differentiableAt.congr_of_eventuallyEq heq

theorem LGVOs_key [CompleteSpace G] [FiniteDimensional ℂ E] {g : E → G} {V : Set E}
    (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) : DifferentiableOn ℂ (fderiv ℂ g) V := by
  intro z0 hz0
  apply DifferentiableAt.differentiableWithinAt
  set b := Module.finBasis ℂ E
  have hrep : fderiv ℂ g = fun z => ∑ i, (ContinuousLinearMap.smulRightL ℂ E G
      (LinearMap.toContinuousLinearMap (b.coord i))) (fderiv ℂ g z (b i)) := by
    funext z
    ext w
    have hw : fderiv ℂ g z w = ∑ i, b.repr w i • fderiv ℂ g z (b i) := by
      calc fderiv ℂ g z w = fderiv ℂ g z (∑ i, b.repr w i • b i) := by rw [b.sum_repr]
        _ = ∑ i, b.repr w i • fderiv ℂ g z (b i) := by rw [map_sum]; simp_rw [map_smul]
    simp [ContinuousLinearMap.smulRightL, hw]
  rw [hrep]
  apply DifferentiableAt.fun_sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℂ E G
    (LinearMap.toContinuousLinearMap (b.coord i))).differentiableAt).comp z0
      (differentiableAt_fderiv_apply_complex hV hg hz0 (b i))

end Aux

section Iter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem differentiableOn_iteratedFDeriv_complex {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedFDeriv ℂ k f) U := by
  intro k
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℂ E F).symm.toContinuousLinearEquiv.differentiable.comp_differentiableOn h
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) => E) F).symm.toContinuousLinearEquiv.differentiable.comp_differentiableOn
      (LGVOs_key hU ih)

theorem iteratedDeriv_line_eq_iteratedFDeriv {f : E → F} {U : Set E} (hU : IsOpen U)
    (hD : ∀ k : ℕ, DifferentiableOn ℂ (iteratedFDeriv ℂ k f) U) (x y : E) :
    ∀ n : ℕ, ∀ t : ℂ, x + t • y ∈ U →
      iteratedDeriv n (fun s : ℂ => f (x + s • y)) t = iteratedFDeriv ℂ n f (x + t • y) (fun _ => y) := by
  intro n
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hT : IsOpen {s : ℂ | x + s • y ∈ U} := hU.preimage (by fun_prop)
    have heq : iteratedDeriv n (fun s : ℂ => f (x + s • y)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℂ n f (x + s • y) (fun _ => y) :=
      Filter.eventually_of_mem (hT.mem_nhds ht) (fun s hs => ih s hs)
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hl := hasDerivAt_along_complex_line ((hD n _ ht).differentiableAt (hU.mem_nhds ht))
    have h3 : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ n f (x + s • y) (fun _ => y))
        ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y))
          (fderiv ℂ (iteratedFDeriv ℂ n f) (x + t • y) y)) t :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y)).hasFDerivAt.comp_hasDerivAt t hl
    rw [h3.deriv, iteratedFDeriv_succ_apply_left]
    rfl

end Iter

theorem inv_mul_div_pow_mul_div_pow_eq (M r e a c : ℝ) (n : ℕ) (hr : 0 < r) :
    c⁻¹ * (M * (a / r) ^ n) * (r / e) ^ n = M * (a ^ n / c) / e ^ n := by
  have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr.ne'
  rw [div_pow, div_pow]
  calc c⁻¹ * (M * (a ^ n / r ^ n)) * (r ^ n / e ^ n)
      = M * (a ^ n / c) / e ^ n * (r ^ n / r ^ n) := by ring
    _ = M * (a ^ n / c) / e ^ n := by rw [div_self hrn, mul_one]

theorem osgood_analyticOnNhd_of_differentiableOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  haveI := FiniteDimensional.proper_rclike ℂ E
  intro x hx
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x hx
  set r := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrU : closedBall x r ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (h.continuousOn.mono hrU)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  have hD := differentiableOn_iteratedFDeriv_complex hU h
  have hbd : ∀ k : ℕ, ‖iteratedFDeriv ℂ k f x‖ ≤ M * ((k : ℝ) / r) ^ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hM x (mem_closedBall_self hr.le)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hρ : 0 < r / k := div_pos hr hkpos
    have claim : ∀ j : ℕ, j ≤ k → ∀ z ∈ closedBall x (r - j * (r / k)),
        ‖iteratedFDeriv ℂ j f z‖ ≤ M * ((k : ℝ) / r) ^ j := by
      intro j
      induction j with
      | zero =>
        intro _ z hz
        simpa using hM z (by simpa using hz)
      | succ j ih =>
        intro hj z hz
        have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
        have hsub : closedBall z (r / k) ⊆ closedBall x (r - j * (r / k)) := by
          intro w hw
          rw [mem_closedBall] at hw hz ⊢
          push_cast at hz
          calc dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
            _ ≤ r / k + (r - (j + 1) * (r / k)) := add_le_add hw hz
            _ = r - j * (r / k) := by ring
        have hsubU : closedBall x (r - j * (r / k)) ⊆ U := by
          refine (closedBall_subset_closedBall ?_).trans hrU
          have : 0 ≤ (j : ℝ) * (r / k) := by positivity
          linarith
        have := cauchy_norm_fderiv_le_div hU (hD j) hρ (hsub.trans hsubU)
          (fun w hw => ih (by omega) w (hsub hw))
        rw [norm_fderiv_iteratedFDeriv] at this
        calc _ ≤ M * ((k : ℝ) / r) ^ j / (r / k) := this
          _ = M * ((k : ℝ) / r) ^ (j + 1) := by rw [pow_succ]; field_simp
    refine claim k le_rfl x ?_
    rw [mem_closedBall, _root_.dist_self]
    rw [mul_div_cancel₀ _ hkpos.ne']
    simp
  set p : FormalMultilinearSeries ℂ E F := fun k => ((k ! : ℂ)⁻¹) • iteratedFDeriv ℂ k f x with hp
  have hr'0 : 0 ≤ r / Real.exp 1 := by positivity
  set r' : NNReal := ⟨r / Real.exp 1, hr'0⟩ with hr'
  have hrad : (r' : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound M fun n => ?_
    have h1 : ‖p n‖ ≤ (n ! : ℝ)⁻¹ * (M * ((n : ℝ) / r) ^ n) := by
      simp only [hp]
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hbd n) (by positivity)
    have h2 : (n : ℝ) ^ n / n ! ≤ (Real.exp 1) ^ n := by
      rw [Real.exp_one_pow]
      exact Real.pow_div_factorial_le_exp (x := (n : ℝ)) (hx := Nat.cast_nonneg n) (n := n)
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    show ‖p n‖ * (r / Real.exp 1) ^ n ≤ M
    calc ‖p n‖ * (r / Real.exp 1) ^ n
        ≤ (n ! : ℝ)⁻¹ * (M * ((n : ℝ) / r) ^ n) * (r / Real.exp 1) ^ n := by gcongr
      _ = M * ((n : ℝ) ^ n / n !) / (Real.exp 1) ^ n := inv_mul_div_pow_mul_div_pow_eq _ _ _ _ _ _ hr
      _ ≤ M * (Real.exp 1) ^ n / (Real.exp 1) ^ n := by gcongr
      _ = M := by field_simp
  have hr'pos : (0 : ENNReal) < r' := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos]
    exact div_pos hr (Real.exp_pos 1)
  refine ⟨p, r', hrad, hr'pos, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < r / Real.exp 1 := by
    rw [Metric.eball_coe, mem_ball_zero_iff] at hy
    exact hy
  have hyr : ‖y‖ < r := hy'.trans_le (div_le_self hr.le (Real.one_le_exp zero_le_one))
  set R := 2 * r / (r + ‖y‖) with hR
  have hden : 0 < r + ‖y‖ := by positivity
  have hR1 : 1 < R := by rw [hR, one_lt_div hden]; linarith
  have hRy : R * ‖y‖ < r := by
    rw [hR, div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith [norm_nonneg y]
  have hball : ∀ t ∈ ball (0 : ℂ) R, x + t • y ∈ U := by
    intro t ht
    apply hrU
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have : ‖t‖ < R := by simpa using ht
    nlinarith [norm_nonneg y, norm_nonneg t]
  have hφ : DifferentiableOn ℂ (fun t : ℂ => f (x + t • y)) (ball 0 R) := fun t ht =>
    (hasDerivAt_along_complex_line ((h _ (hball t ht)).differentiableAt
      (hU.mem_nhds (hball t ht)))).differentiableAt.differentiableWithinAt
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR1
  have hs := Complex.hasSum_taylorSeries_on_ball hφ h1
  have hx0 : x + (0 : ℂ) • y ∈ U := by simpa using hx
  convert hs using 1
  · funext n
    rw [iteratedDeriv_line_eq_iteratedFDeriv hU hD x y n 0 hx0]
    simp [hp]
  · simp

end MumfordTateTateForms.LG
