import Gln.ForMathlib.Complex.Plurisubharmonic.MaximumPrinciple
later_mathlib

open Filter Topology Set Metric MeasureTheory Real InnerProductSpace

instance instIsProbabilityMeasureUnitAddCircleVolume_forMathlib : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

@[fun_prop]
theorem Continuous.integrable_circle {f : UnitAddCircle → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Complex.exists_toCircle_eq {t : ℂ} (ht : t ∈ sphere 0 1) :
    ∃ x : UnitAddCircle, x.toCircle = t := by
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle one_ne_zero).surjective ⟨t, ht⟩
  exact ⟨x, by rw [← AddCircle.homeomorphCircle_apply one_ne_zero, hx]⟩

theorem Metric.mul_mem_ball {t z : ℂ} {ρ : ℝ} (ht : t ∈ ball 0 ρ) (hz : z ∈ closedBall 0 1) :
    t * z ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at ht ⊢
  grw [norm_mul, mem_closedBall_zero_iff.1 hz, mul_one, ht]

theorem Real.circleAverage_eq_integral_toCircle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℂ → F) : circleAverage g 0 1 = ∫ x : UnitAddCircle, g x.toCircle := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, circleAverage_def]
  simpa [AddCircle.toCircle_apply_mk, circleMap] using (intervalIntegral.integral_comp_mul_left
    (a := 0) (b := 1) (fun θ ↦ g (circleMap 0 1 θ)) two_pi_pos.ne').symm

theorem Differentiable.integral_re_toCircle {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ∫ x : UnitAddCircle, (h x.toCircle).re = (h 0).re := by
  rw [← circleAverage_eq_integral_toCircle fun t ↦ (h t).re,
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun t _ ↦ (hh.analyticAt t).harmonicAt_re]

namespace SeveralVariables

theorem exists_differentiable_abs_sub_re_toCircle_lt {g : UnitAddCircle → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ x, |g x - (h x.toCircle).re| < ε := by
  have monomial (c : ℂ) (n : ℤ) : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      ∀ x : UnitAddCircle, (h x.toCircle).re = (c * fourier n x).re := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact ⟨(c * · ^ m), by fun_prop, fun x ↦ by simp [AddCircle.toCircle_nsmul]⟩
    · refine ⟨(starRingEnd ℂ c * · ^ m), by fun_prop, fun x ↦ ?_⟩
      rw [fourier_neg]
      simp [AddCircle.toCircle_nsmul, -map_pow]
  choose h hh re_eq using monomial
  let G : C(UnitAddCircle, ℂ) := ⟨fun x ↦ g x, by fun_prop⟩
  obtain ⟨f, hf, close⟩ := (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    span_fourier_closure_eq_top).exists_dist_lt G hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨∑ n ∈ c.support, h (c n) n, .sum fun n _ ↦ hh _ n, fun x ↦ ?_⟩
  grw [← ContinuousMap.dist_apply_le_dist x, dist_eq_norm, ← Complex.abs_re_le_norm] at close
  simpa [G, Finsupp.sum, re_eq] using close

theorem exists_differentiable_abs_sub_re_lt {g : ℂ → ℝ} {c : ℂ} {R ε : ℝ}
    (hg : ContinuousOn g (sphere c R)) (hR : 0 < R) (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ sphere c R, |g z - (h z).re| < ε := by
  obtain ⟨h, hh, close⟩ := exists_differentiable_abs_sub_re_toCircle_lt
    (g := fun x ↦ g (c + R * x.toCircle))
      (hg.comp_continuous (by fun_prop) (by simp [abs_of_pos hR])) hε
  refine ⟨fun z ↦ h ((z - c) / R), by fun_prop, fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ :=
    Complex.exists_toCircle_eq (t := (z - c) / R) (by simp_all [abs_of_pos hR, hR.ne'])
  simpa [hx, mul_div_cancel₀, hR.ne'] using close x

theorem exists_differentiable_norm_exp_mem_Ioo {u : ℂ → ℝ} {c : ℂ} {R t : ℝ}
    (hu : ContinuousOn u (sphere c R)) (pos : ∀ z ∈ sphere c R, 0 < u z) (hR : 0 < R)
    (ht : t ∈ Ioo 0 1) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∈ sphere c R, ‖(h z).exp‖ ∈ Ioo (u z * t) (u z) := by
  obtain ⟨h, hh, close⟩ := exists_differentiable_abs_sub_re_lt
    ((hu.log (pos · · |>.ne')).add_const (t.log / 2)) hR (half_pos (neg_pos.2 (log_neg ht.1 ht.2)))
  refine ⟨h, hh, fun z hz ↦ ?_⟩
  rw [Complex.norm_exp, ← exp_log (pos z hz), ← exp_log ht.1, ← exp_add]
  constructor <;> gcongr <;> linarith [abs_lt.1 (close z hz)]

theorem exists_harmonic_mem_convex_on_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {R : ℝ} (hR : 0 < R) {S : sphere (0 : ℂ) R → Set V}
    (isOpen : IsOpen {a : _ × V | a.2 ∈ S a.1}) (convex : ∀ a, Convex ℝ (S a))
    (nonempty : ∀ a, (S a).Nonempty) : ∃ P : ℂ → V, HarmonicOnNhd P univ ∧ ∀ a, P a.1 ∈ S a := by
  let b := Module.finBasis ℝ V
  obtain ⟨σ, mem⟩ : ∃ σ : C(sphere (0 : ℂ) R, V), ∀ a, σ a ∈ S a :=
    exists_continuous_forall_mem_convex_of_local_const convex fun a ↦
      (nonempty a).imp fun q ↦ (isOpen.preimage (.prodMk_left q)).mem_nhds
  obtain ⟨ε, hε, near⟩ : ∃ ε > 0,
      thickening ε (range fun a ↦ (a, b.equivFunL (σ a))) ⊆ {a | ∑ k, a.2 k • b k ∈ S a.1} :=
    (isCompact_range (by fun_prop)).exists_thickening_subset_open
      (isOpen.preimage (f := Prod.map id fun x : _ → ℝ ↦ ∑ k, x k • b k) (by fun_prop))
      (by simpa [range_subset_iff] using mem)
  obtain ⟨g, rfl⟩ := σ.exists_restrict_eq isClosed_sphere
  choose H hH close using fun k ↦ exists_differentiable_abs_sub_re_lt
    (g := fun t ↦ b.equivFunL (g t) k) (c := 0) (by fun_prop) hR hε
  let L : (_ → ℂ) →L[ℝ] V := ∑ k, (Complex.reCLM ∘L .proj k).smulRight (b k)
  refine ⟨L ∘ fun t k ↦ H k t,
    fun t _ ↦ ((differentiable_pi.2 hH).analyticAt t).harmonicAt.comp_CLM L, fun a ↦ ?_⟩
  suffices (a, fun k ↦ (H k a).re) ∈ thickening ε _ by simpa [L] using near this
  refine mem_thickening_iff.2 ⟨_, ⟨a, rfl⟩, ?_⟩
  simpa [dist_pi_lt_iff hε, hε, dist_comm (H _ _).re] using! fun k ↦ close k a a.2

theorem exists_entire_re_majorant_le_integral_add {g : UnitAddCircle → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ x, g x < (h x.toCircle).re) ∧
      (h 0).re ≤ (∫ x, g x) + ε * 2 := by
  obtain ⟨h, hh, close⟩ :=
    exists_differentiable_abs_sub_re_toCircle_lt (g := (g · + ε)) (by fun_prop) hε
  refine ⟨h, hh, fun x ↦ by linarith [abs_lt.1 (close x)], ?_⟩
  have continuous := hh.continuous
  calc (h 0).re = ∫ x : UnitAddCircle, (h x.toCircle).re := hh.integral_re_toCircle.symm
    _ ≤ ∫ x, g x + ε * 2 := integral_mono (Continuous.integrable_circle (by fun_prop))
        (by fun_prop) fun x ↦ by linarith [abs_lt.1 (close x)]
    _ = _ := by simp (disch := fun_prop) [integral_add]

theorem PlurisubharmonicOn.le_integral_circle {w : ℂ → EReal} {v : ℂ}
    (hw : PlurisubharmonicOn w (closedBall 0 ‖v‖))
    (ne : v ≠ 0) {g : UnitAddCircle → ℝ} (hg : Continuous g) (hle : ∀ x, w (v * x.toCircle) ≤ g x) :
    w 0 ≤ ∫ x, g x := by
  refine EReal.le_coe_of_forall_pos_le_add_mul 2 fun ε hε ↦ ?_
  obtain ⟨h, hh, lt_re, mean⟩ := exists_entire_re_majorant_le_integral_add hg hε
  have on_circle (t : ℂ) (ht : t ∈ sphere 0 ‖v‖) : w t ≤ (h (t / v)).re := by
    obtain ⟨x, eq⟩ := Complex.exists_toCircle_eq (t := t / v) (by simp_all)
    grw [← eq, ← lt_re x, ← hle x, eq, mul_div_cancel₀ _ ne]
  grw [hw.le_re_of_le_re_sphere (norm_nonneg v) (by fun_prop) on_circle, zero_div, mean]

theorem integral_circle_le_add_of_leviForm_le {u : ℂ → ℝ} {b ρ : ℝ} {v : ℂ}
    (hv : v ∈ ball 0 ρ) (ne : v ≠ 0)
    (hu : ∀ t ∈ ball (0 : ℂ) ρ, ContDiffAt ℝ 2 u t ∧ leviFormDiag u t 1 ≤ b) {g : UnitAddCircle → ℝ}
    (hg : Continuous g) (g_le : ∀ x, g x ≤ u (v * x.toCircle)) : ∫ x, g x ≤ u 0 + b * ‖v‖ ^ 2 := by
  have subharmonic : PlurisubharmonicOn (fun t ↦ (b * ‖t‖ ^ 2 - u t : ℝ)) (ball 0 ρ) :=
    fun t ht ↦ (hu t ht).elim plurisubharmonicAt_mul_norm_sq_sub
  have le : b * ‖(0 : ℂ)‖ ^ 2 - u 0 ≤ ∫ x, b * ‖v‖ ^ 2 - g x :=
    EReal.coe_le_coe_iff.1 <|
      (subharmonic.mono (closedBall_subset_ball (by simpa using hv))).le_integral_circle ne
      (by fun_prop) fun x ↦ EReal.coe_le_coe (by simpa using sub_le_sub_left (g_le x) (b * ‖v‖ ^ 2))
  simpa [integral_sub (integrable_const _) hg.integrable_circle, le_sub_iff_add_le] using le

end SeveralVariables
