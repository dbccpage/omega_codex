import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section

namespace AbcNumberFields.Torelli.Abel.ClosedFormPrimitive.ClosedForm

open Complex Set Metric Filter
open scoped ComplexConjugate Topology ContDiff

def formMap (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap

theorem formMap_apply (a b v : ℂ) : formMap a b v = a * v + b * conj v := by
  simp [formMap]

def segInt (A B : ℂ → ℂ) (z w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (A (z + t * (w - z)) * (w - z) + B (z + t * (w - z)) * conj (w - z))

def segDeriv (A B : ℂ → ℂ) (c w : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  ((t : ℂ) * (w - c)) • fderiv ℝ A (c + t * (w - c)) + ((t : ℂ) * conj (w - c)) • fderiv ℝ B (c + t * (w - c)) +
    formMap (A (c + t * (w - c))) (B (c + t * (w - c)))

private theorem norm_formMap_le (a b : ℂ) : ‖formMap a b‖ ≤ ‖a‖ + ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [formMap_apply]
    calc ‖a * v + b * conj v‖ ≤ ‖a * v‖ + ‖b * conj v‖ := norm_add_le _ _
      _ = (‖a‖ + ‖b‖) * ‖v‖ := by simp only [norm_mul, Complex.norm_conj]; ring

private theorem seg_mem {c w x : ℂ} {r δ : ℝ} (hw : w ∈ ball c r) (hδ : closedBall w δ ⊆ ball c r)
    (hx : x ∈ closedBall w δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c + t * (x - c) ∈ ball c r := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hw)
  have := (convex_ball c r).add_smul_sub_mem hc (hδ hx) ht
  simpa [Complex.real_smul] using this

private theorem hasFDerivAt_integrand {A B : ℂ → ℂ} {c x : ℂ} {t : ℝ}
    (hA : DifferentiableAt ℝ A (c + t * (x - c))) (hB : DifferentiableAt ℝ B (c + t * (x - c))) :
    HasFDerivAt (fun y => A (c + t * (y - c)) * (y - c) + B (c + t * (y - c)) * conj (y - c))
      (segDeriv A B c x t) x := by
  have h1 : HasFDerivAt (fun y : ℂ => y - c) (ContinuousLinearMap.id ℝ ℂ) x := (hasFDerivAt_id x).sub_const c
  have hp : HasFDerivAt (fun y : ℂ => c + (t : ℂ) * (y - c)) ((t : ℂ) • ContinuousLinearMap.id ℝ ℂ) x := by
    exact ((h1.const_smul (t : ℂ)).const_add c).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  have h2 : HasFDerivAt (fun y : ℂ => conj (y - c)) Complex.conjCLE.toContinuousLinearMap x := by
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x h1).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  have hA' := (hA.hasFDerivAt.comp x hp).mul h1
  have hB' := (hB.hasFDerivAt.comp x hp).mul h2
  refine (hA'.add hB').congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [segDeriv, formMap_apply]
  ring

theorem hasFDerivAt_segInt_integral {A B : ℂ → ℂ} {c : ℂ} {r : ℝ} (hA : ContDiffOn ℝ 1 A (ball c r))
    (hB : ContDiffOn ℝ 1 B (ball c r)) {w : ℂ} (hw : w ∈ ball c r) :
    HasFDerivAt (segInt A B c) (∫ t in (0 : ℝ)..1, segDeriv A B c w t) w := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 isOpen_ball w hw
  have hδU : closedBall w (ε / 2) ⊆ ball c r := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hseg : ∀ x ∈ closedBall w (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1, c + t * (x - c) ∈ ball c r :=
    fun x hx t ht => seg_mem hw hδU hx ht
  set K := (fun q : ℂ × ℝ => c + q.2 * (q.1 - c)) '' (closedBall w (ε / 2) ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := ((isCompact_closedBall w (ε / 2)).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ ball c r := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hseg x hx t ht
  have hdA := hA.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hdB := hB.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun p => ‖A p‖ + ‖B p‖ + ‖fderiv ℝ A p‖ + ‖fderiv ℝ B p‖)
    ((((hA.continuousOn.norm.add hB.continuousOn.norm).add hdA.norm).add hdB.norm).mono hKU)
  have hMK : ∀ x ∈ closedBall w (ε / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖A (c + t * (x - c))‖ + ‖B (c + t * (x - c))‖ + ‖fderiv ℝ A (c + t * (x - c))‖ +
        ‖fderiv ℝ B (c + t * (x - c))‖ ≤ M := fun x hx t ht => by
    have := hM _ ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    rwa [Real.norm_of_nonneg (by positivity)] at this
  have hdiff : ∀ p ∈ ball c r, DifferentiableAt ℝ A p ∧ DifferentiableAt ℝ B p := fun p hp =>
    ⟨(hA.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hp),
      (hB.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hp)⟩
  have hI : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hlin : Continuous fun t : ℝ => (t : ℂ) := continuous_ofReal
  have hcont : ∀ x ∈ closedBall w (ε / 2), ContinuousOn
      (fun t : ℝ => A (c + t * (x - c)) * (x - c) + B (c + t * (x - c)) * conj (x - c)) (Icc 0 1) :=
    fun x hx => by
      have hmap : MapsTo (fun t : ℝ => c + t * (x - c)) (Icc 0 1) (ball c r) := fun t ht => hseg x hx t ht
      have hp : ContinuousOn (fun t : ℝ => c + t * (x - c)) (Icc 0 1) := by fun_prop
      exact ((hA.continuousOn.comp hp hmap).mul continuousOn_const).add
        ((hB.continuousOn.comp hp hmap).mul continuousOn_const)
  have hwK : w ∈ closedBall w (ε / 2) := mem_closedBall_self (by positivity)
  have hcontD : ContinuousOn (segDeriv A B c w) (Icc 0 1) := by
    have hmap : MapsTo (fun t : ℝ => c + t * (w - c)) (Icc 0 1) (ball c r) := fun t ht => hseg w hwK t ht
    have hp : ContinuousOn (fun t : ℝ => c + t * (w - c)) (Icc 0 1) := by fun_prop
    have h1 : ContinuousOn (fun t : ℝ => ((t : ℂ) * (w - c))) (Icc 0 1) := by fun_prop
    have h2 : ContinuousOn (fun t : ℝ => ((t : ℂ) * conj (w - c))) (Icc 0 1) := by fun_prop
    have h3 : ContinuousOn (fun t : ℝ => formMap (A (c + t * (w - c))) (B (c + t * (w - c)))) (Icc 0 1) := by
      unfold formMap
      exact ((hA.continuousOn.comp hp hmap).smul continuousOn_const).add
        ((hB.continuousOn.comp hp hmap).smul continuousOn_const)
    exact ((h1.smul (hdA.comp hp hmap)).add (h2.smul (hdB.comp hp hmap))).add h3
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (x₀ := w)
    (F := fun x t => A (c + t * (x - c)) * (x - c) + B (c + t * (x - c)) * conj (x - c))
    (F' := segDeriv A B c) (bound := fun _ => 2 * (‖w - c‖ + ε / 2 + 1) * M)
    (ball_mem_nhds w (half_pos hε))
    (eventually_of_mem (ball_mem_nhds w (half_pos hε)) fun x hx => ?_) ?_ ((hcontD.mono hI).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht x hx => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx => ?_)
  · exact key
  · exact ((hcont x (ball_subset_closedBall hx)).mono hI).aestronglyMeasurable measurableSet_uIoc
  · rw [← uIcc_of_le (zero_le_one' ℝ)] at hcont
    exact (hcont w hwK).intervalIntegrable
  · have hx' := ball_subset_closedBall hx
    have ht' := hI ht
    have hb := hMK x hx' t ht'
    have hxc : ‖x - c‖ ≤ ‖w - c‖ + ε / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub x w c
      have hxw : ‖x - w‖ ≤ ε / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hx'
      linarith
    have htn : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]; exact ht'.2
    have h1 : ‖(t : ℂ) * (x - c)‖ ≤ ‖w - c‖ + ε / 2 + 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg (t : ℂ), norm_nonneg (x - c)]
    have h2 : ‖(t : ℂ) * conj (x - c)‖ ≤ ‖w - c‖ + ε / 2 + 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (t : ℂ), norm_nonneg (x - c)]
    have hM0 : 0 ≤ M := le_trans (by positivity) hb
    have hR : 0 ≤ ‖w - c‖ + ε / 2 := by positivity
    calc ‖segDeriv A B c x t‖
        ≤ ‖(t : ℂ) * (x - c)‖ * ‖fderiv ℝ A (c + t * (x - c))‖ +
            ‖(t : ℂ) * conj (x - c)‖ * ‖fderiv ℝ B (c + t * (x - c))‖ +
            (‖A (c + t * (x - c))‖ + ‖B (c + t * (x - c))‖) := by
          unfold segDeriv
          refine (norm_add₃_le).trans ?_
          gcongr
          · exact (norm_smul _ _).le
          · exact (norm_smul _ _).le
          · exact norm_formMap_le _ _
      _ ≤ (‖w - c‖ + ε / 2 + 1) * (‖A (c + t * (x - c))‖ + ‖B (c + t * (x - c))‖ +
            ‖fderiv ℝ A (c + t * (x - c))‖ + ‖fderiv ℝ B (c + t * (x - c))‖) := by
          nlinarith [norm_nonneg (fderiv ℝ A (c + t * (x - c))), norm_nonneg (fderiv ℝ B (c + t * (x - c))),
            norm_nonneg (A (c + t * (x - c))), norm_nonneg (B (c + t * (x - c)))]
      _ ≤ 2 * (‖w - c‖ + ε / 2 + 1) * M := by nlinarith
  · have hx' := ball_subset_closedBall hx
    have hp := hseg x hx' t (hI ht)
    exact hasFDerivAt_integrand (hdiff _ hp).1 (hdiff _ hp).2

theorem integral_segDeriv {A B : ℂ → ℂ} {c : ℂ} {r : ℝ} (hA : ContDiffOn ℝ 1 A (ball c r))
    (hB : ContDiffOn ℝ 1 B (ball c r)) (hcl : ∀ z ∈ ball c r, dzBar A z = dz B z) {w : ℂ}
    (hw : w ∈ ball c r) : ∫ t in (0 : ℝ)..1, segDeriv A B c w t = formMap (A w) (B w) := by
  have hr : ∀ t ∈ uIcc (0 : ℝ) 1, c + t * (w - c) ∈ ball c r := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using
      (convex_ball c r).add_smul_sub_mem (mem_ball_self (pos_of_mem_ball hw)) hw ht
  have hpc : Continuous fun t : ℝ => c + t * (w - c) := by fun_prop
  have hAd : ∀ z ∈ ball c r, DifferentiableAt ℝ A z := fun z hz =>
    (hA.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hBd : ∀ z ∈ ball c r, DifferentiableAt ℝ B z := fun z hz =>
    (hB.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : ContinuousOn (fun t : ℝ => fderiv ℝ A (c + t * (w - c))) (uIcc 0 1) :=
    (hA.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hpc.continuousOn hr
  have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ B (c + t * (w - c))) (uIcc 0 1) :=
    (hB.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp hpc.continuousOn hr
  have h3 : ContinuousOn (fun t : ℝ => A (c + t * (w - c))) (uIcc 0 1) :=
    hA.continuousOn.comp hpc.continuousOn hr
  have h4 : ContinuousOn (fun t : ℝ => B (c + t * (w - c))) (uIcc 0 1) :=
    hB.continuousOn.comp hpc.continuousOn hr
  have hof : ContinuousOn (fun t : ℝ => (t : ℂ)) (uIcc 0 1) := Complex.continuous_ofReal.continuousOn
  have hcont : ContinuousOn (segDeriv A B c w) (uIcc 0 1) :=
    (((hof.mul continuousOn_const).smul h1).add ((hof.mul continuousOn_const).smul h2)).add
      ((h3.smul continuousOn_const).add (h4.smul continuousOn_const))
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.intervalIntegral_apply hcont.intervalIntegrable]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => (s : ℂ) * (A (c + s * (w - c)) * v + B (c + s * (w - c)) * conj v))
      (segDeriv A B c w t v) t := by
    intro t ht
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hp : HasDerivAt (fun s : ℝ => c + (s : ℂ) * (w - c)) (w - c) t := by
      simpa using (hs.mul_const (w - c)).const_add c
    have hA' := (hAd _ (hr t ht)).hasFDerivAt.comp_hasDerivAt t hp
    have hB' := (hBd _ (hr t ht)).hasFDerivAt.comp_hasDerivAt t hp
    have := hs.mul ((hA'.mul_const v).add (hB'.mul_const (conj v)))
    refine this.congr_deriv ?_
    simp only [segDeriv, formMap_apply, add_apply, smul_apply,
      smul_eq_mul, Function.comp_def]
    rw [fderiv_eq_dz_add_dzBar, fderiv_eq_dz_add_dzBar, fderiv_eq_dz_add_dzBar, fderiv_eq_dz_add_dzBar, hcl _ (hr t ht)]
    simp only [map_sub, one_mul, Pi.add_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont.clm_apply continuousOn_const).intervalIntegrable)]
  simp [formMap_apply]

theorem hasFDerivAt_segInt {A B : ℂ → ℂ} {c : ℂ} {r : ℝ} (hA : ContDiffOn ℝ 1 A (ball c r))
    (hB : ContDiffOn ℝ 1 B (ball c r)) (hcl : ∀ z ∈ ball c r, dzBar A z = dz B z) {w : ℂ}
    (hw : w ∈ ball c r) : HasFDerivAt (segInt A B c) (formMap (A w) (B w)) w :=
  integral_segDeriv hA hB hcl hw ▸ hasFDerivAt_segInt_integral hA hB hw

theorem segInt_eq_sub {F A B : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U)
    (hF : ∀ z ∈ U, HasFDerivAt F (formMap (A z) (B z)) z) (hA : ContinuousOn A U)
    (hB : ContinuousOn B U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : segInt A B z w = F w - F z := by
  have hr : ∀ t ∈ uIcc (0 : ℝ) 1, z + t * (w - z) ∈ U := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simpa [Complex.real_smul] using hU.add_smul_sub_mem hz hw ht
  have hp : Continuous fun t : ℝ => z + t * (w - z) := by fun_prop
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (z + s * (w - z)))
      (A (z + t * (w - z)) * (w - z) + B (z + t * (w - z)) * conj (w - z)) t := by
    intro t ht
    have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hq : HasDerivAt (fun s : ℝ => z + (s : ℂ) * (w - z)) (w - z) t := by
      simpa using (hs.mul_const (w - z)).const_add z
    simpa [formMap_apply, Function.comp_def] using (hF _ (hr t ht)).comp_hasDerivAt t hq
  have hcont : ContinuousOn
      (fun t : ℝ => A (z + t * (w - z)) * (w - z) + B (z + t * (w - z)) * conj (w - z)) (uIcc 0 1) :=
    ((hA.comp hp.continuousOn hr).mul continuousOn_const).add
      ((hB.comp hp.continuousOn hr).mul continuousOn_const)
  unfold segInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

theorem exists_primitive {A B : ℂ → ℂ} {c : ℂ} {r : ℝ} (hA : ContDiffOn ℝ ∞ A (ball c r))
    (hB : ContDiffOn ℝ ∞ B (ball c r)) (hcl : ∀ z ∈ ball c r, dzBar A z = dz B z) :
    ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F (ball c r) ∧ ∀ z ∈ ball c r, dz F z = A z ∧ dzBar F z = B z ∧
      ∀ w ∈ ball c r, segInt A B z w = F w - F z := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hD : ∀ z ∈ ball c r, HasFDerivAt (segInt A B c) (formMap (A z) (B z)) z := fun z hz =>
    hasFDerivAt_segInt (hA.of_le h1) (hB.of_le h1) hcl hz
  refine ⟨segInt A B c, ?_, fun z hz => ⟨?_, ?_,
    fun w hw => segInt_eq_sub (convex_ball c r) hD hA.continuousOn hB.continuousOn hz hw⟩⟩
  · rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, ?_⟩
    have : ContDiffOn ℝ ∞ (fun z => formMap (A z) (B z)) (ball c r) := by
      unfold formMap
      exact (hA.smul contDiffOn_const).add (hB.smul contDiffOn_const)
    exact this.congr fun z hz => (hD z hz).fderiv
  · rw [dz, (hD z hz).fderiv, formMap_apply, formMap_apply]
    simp only [map_one, Complex.conj_I]
    linear_combination ((B z - A z) / 2) * I_sq
  · rw [dzBar, (hD z hz).fderiv, formMap_apply, formMap_apply]
    simp only [map_one, Complex.conj_I]
    linear_combination ((A z - B z) / 2) * I_sq

end AbcNumberFields.Torelli.Abel.ClosedFormPrimitive.ClosedForm
