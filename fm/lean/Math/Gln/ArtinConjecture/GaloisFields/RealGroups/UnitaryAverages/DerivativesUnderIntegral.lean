import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.TestFunctionAverage
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AverageDecay

theorem swap_iter {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (f : Y → E → ℂ) (c : Y → ℂ) (hc : Continuous c)
    (hf : ∀ y, ContDiffOn ℝ ∞ (f y) U)
    (hj : ∀ m : ℕ, ContinuousOn (fun p : E × Y => iteratedFDeriv ℝ m (f p.2) p.1) (U ×ˢ Set.univ)) :
    ∀ m : ℕ, ∀ x ∈ U, iteratedFDeriv ℝ m (fun x => ∫ y, f y x * c y ∂μ) x =
      ∫ y, c y • iteratedFDeriv ℝ m (f y) x ∂μ := by
  have intg : ∀ {F : Type} [NormedAddCommGroup F] {g : Y → F}, Continuous g → Integrable g μ := fun hg =>
    integrableOn_univ.1 (hg.continuousOn.integrableOn_compact isCompact_univ)
  have cy : ∀ m : ℕ, ∀ x ∈ U, Continuous fun y => iteratedFDeriv ℝ m (f y) x := fun m x hx =>
    continuousOn_univ.1 ((hj m).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y _ => ⟨hx, trivial⟩)
  intro m
  induction m with
  | zero =>
    intro x hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have h0 := (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toLinearIsometry.integral_comp_comm (μ := μ)
      (fun y => f y x * c y)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h0
    rw [← h0]
    refine integral_congr_ae (.of_forall fun y => ?_)
    ext v
    simp [mul_comm]
  | succ m ih =>
    intro x hx
    set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ with he
    have hDF : ∀ (y : Y) (x' : E), fderiv ℝ (iteratedFDeriv ℝ m (f y)) x' =
        e (iteratedFDeriv ℝ (m + 1) (f y) x') := by
      intro y x'
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    have esm : ∀ (a : ℂ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℂ), e (a • T) = a • e T := by
      intro a T; ext v w; simp [he]
    have cDF : ContinuousOn (fun p : E × Y => c p.2 • fderiv ℝ (iteratedFDeriv ℝ m (f p.2)) p.1)
        (U ×ˢ Set.univ) := by
      refine (e.continuous.comp_continuousOn ((hc.comp continuous_snd).continuousOn.smul
        (hj (m + 1)))).congr fun p _ => ?_
      show _ = e (c p.2 • iteratedFDeriv ℝ (m + 1) (f p.2) p.1)
      rw [esm, hDF]
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    have hK : Metric.closedBall x (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hrU
    have hKc : IsCompact (Metric.closedBall x (r / 2) ×ˢ (Set.univ : Set Y)) :=
      (isCompact_closedBall x (r / 2)).prod isCompact_univ
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
      (f := fun p : E × Y => c p.2 • fderiv ℝ (iteratedFDeriv ℝ m (f p.2)) p.1)
      (by exact cDF.mono (Set.prod_mono hK subset_rfl))
    have cFx : ∀ x' ∈ U, Continuous fun y => c y • fderiv ℝ (iteratedFDeriv ℝ m (f y)) x' := fun x' hx' =>
      continuousOn_univ.1 (cDF.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y _ => ⟨hx', trivial⟩)
    have hev : iteratedFDeriv ℝ m (fun x => ∫ y, f y x * c y ∂μ) =ᶠ[𝓝 x]
        fun x => ∫ y, c y • iteratedFDeriv ℝ m (f y) x ∂μ :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    have hD : HasFDerivAt (fun x => ∫ y, c y • iteratedFDeriv ℝ m (f y) x ∂μ)
        (∫ y, c y • fderiv ℝ (iteratedFDeriv ℝ m (f y)) x ∂μ) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (bound := fun _ => C)
        (F' := fun x y => c y • fderiv ℝ (iteratedFDeriv ℝ m (f y)) x) (Metric.ball_mem_nhds x (half_pos hr))
        ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [hU.mem_nhds hx] with x' hx' using
          (intg ((hc.smul (cy m x' hx')))).aestronglyMeasurable
      · exact intg (hc.smul (cy m x hx))
      · exact (intg (cFx x hx)).aestronglyMeasurable
      · exact .of_forall fun y x' hx' => hC (x', y) ⟨Metric.ball_subset_closedBall hx', trivial⟩
      · exact integrable_const C
      · refine .of_forall fun y x' hx' => ?_
        have hx'U : x' ∈ U := hrU (Metric.ball_subset_ball (by linarith) hx')
        have hca : ContDiffAt ℝ ∞ (f y) x' := (hf y).contDiffAt (hU.mem_nhds hx'U)
        have hdiff := hca.differentiableAt_iteratedFDeriv (m := m) (by exact_mod_cast WithTop.coe_lt_top _)
        exact hdiff.hasFDerivAt.const_smul (c y)
    have h1 := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℂ)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℂ) e.symm.toLinearIsometry (μ := μ)
      (fun y => c y • fderiv ℝ (iteratedFDeriv ℝ m (f y)) x)
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h1
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, hD.fderiv, ← he, ← h1]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show e.symm (c y • fderiv ℝ (iteratedFDeriv ℝ m (f y)) x) = _
    rw [hDF, ← esm, LinearIsometryEquiv.symm_apply_apply]
end ArtinGaloisProofs.AverageDecay
