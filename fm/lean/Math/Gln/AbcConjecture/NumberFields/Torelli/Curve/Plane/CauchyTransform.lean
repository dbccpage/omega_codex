import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.StokesPole
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.Residues

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

def PlaneK (w : ℂ) : ℂ := ((π : ℂ) * w)⁻¹

theorem Plane_K_norm (w : ℂ) : ‖PlaneK w‖ = π⁻¹ * ‖w‖⁻¹ := by
  rw [PlaneK, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_inv]

theorem locallyIntegrable_cauchyKernel : LocallyIntegrable PlaneK volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := π⁻¹) (α := 1) (by simp) (by simp)
    (Eventually.of_forall fun x => ?_) ?_
  · rw [Plane_K_norm, Real.rpow_neg_one]
  · unfold PlaneK; fun_prop

theorem Plane_conv_int {G : ℂ → ℂ} (hG : Continuous G) (hcG : HasCompactSupport G) (z : ℂ) :
    Integrable fun t => PlaneK t * G (z - t) :=
  (hcG.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_cauchyKernel hG) z

theorem cauchy_transform (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧
    (∀ z, dzBar v z = f z) ∧ Tendsto v (cocompact ℂ) (𝓝 0) := by
  set L := ContinuousLinearMap.mul ℝ ℂ
  set v : ℂ → ℂ := convolution PlaneK f L volume with hv
  have h1 : ContDiff ℝ 1 f := h.of_le (by simp)
  have hvapp : ∀ z, v z = ∫ t, PlaneK t * f (z - t) := fun z => rfl
  refine ⟨v, hc.contDiff_convolution_right L locallyIntegrable_cauchyKernel h, fun z => ?_, ?_⟩
  ·
    have hge : ∀ e : ℂ, Continuous fun x => fderiv ℝ f x e := fun e =>
      (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hgc : ∀ e : ℂ, HasCompactSupport fun x => fderiv ℝ f x e := fun e => hc.fderiv_apply (𝕜 := ℝ) e
    have hD := hc.hasFDerivAt_convolution_right L locallyIntegrable_cauchyKernel h1 z
    have hfd : ∀ e : ℂ, fderiv ℝ v z e = ∫ t, PlaneK t * fderiv ℝ f (z - t) e := by
      intro e
      rw [hD.fderiv]
      have hint : Integrable fun t => (L.precompR ℂ) (PlaneK t) (fderiv ℝ f (z - t)) :=
        (hc.fderiv (𝕜 := ℝ)).convolutionExists_right (L.precompR ℂ) locallyIntegrable_cauchyKernel
          (h1.continuous_fderiv one_ne_zero) z
      rw [convolution_def, ContinuousLinearMap.integral_apply hint]
      rfl
    have hdz : dzBar v z = ∫ t, PlaneK t * dzBar f (z - t) := by
      simp only [dzBar]
      rw [hfd 1, hfd I, ← integral_const_mul, ← integral_add (Plane_conv_int (hge 1) (hgc 1) z)
        ((Plane_conv_int (hge I) (hgc I) z).const_mul I), ← integral_div]
      congr 1; funext t; ring
    rw [hdz]
    set Φ : ℂ → ℂ := fun u => f u * PlaneK (z - u) with hΦ
    have hKd : ∀ u, u ≠ z → DifferentiableAt ℂ (fun u => PlaneK (z - u)) u := fun u hu => by
      unfold PlaneK
      exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).inv
        (by simp [Real.pi_ne_zero, sub_eq_zero, Ne.symm hu])
    have hΦc : ∀ u, u ≠ z → ContDiffAt ℝ 1 Φ u := fun u hu => by
      have hK : ContDiffAt ℝ 1 (fun u => PlaneK (z - u)) u := by
        unfold PlaneK
        exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).inv
          (by simp [Real.pi_ne_zero, sub_eq_zero, Ne.symm hu])
      exact h1.contDiffAt.mul hK
    have hΦd : ∀ u, u ≠ z → dzBar Φ u = dzBar f u * PlaneK (z - u) := fun u hu => by
      rw [dzBar_mul ((h1.differentiable one_ne_zero) u) ((hKd u hu).restrictScalars ℝ), dzBar_eq_zero_of_holomorphic (hKd u hu)]
      ring
    have hΦi : Integrable (dzBar Φ) := by
      have hcd : Continuous (dzBar f) := continuous_iff_continuousAt.2 fun x =>
        (contDiffAt_dzBar (n := 0) (by simpa using h1.contDiffAt)).continuousAt
      have hsd : HasCompactSupport (dzBar f) := hc.mono' fun u hu => by
        by_contra h'; exact hu (dzBar_eq_zero_of_notMem_tsupport h')
      have hi0 := (Plane_conv_int (G := dzBar f) hcd hsd z).comp_sub_left z
      refine hi0.congr ?_
      filter_upwards [(countable_singleton z).ae_notMem volume] with u hu
      rw [hΦd u hu, sub_sub_cancel, mul_comm]
    have hres : HasResC Φ z (-(f z) / π) := by
      refine hasResC_of_tendsto (eventually_nhdsWithin_of_forall fun u hu => (hΦc u hu).continuousAt) ?_
      have ht : Tendsto (fun u => -(f u) / π) (𝓝[≠] z) (𝓝 (-(f z) / π)) :=
        ((h.continuous.tendsto z).neg.div_const _).mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h0 : u - z ≠ 0 := sub_ne_zero.2 hu
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [Φ, PlaneK]
      have h0' : z - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
      field_simp
      ring
    have hpole := integral_dzBar_pole hΦc (hc.mul_right) hΦi hres
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show f z = ∫ u, dzBar Φ u by rw [hpole]; field_simp]
    rw [← integral_sub_left_eq_self (fun t => PlaneK t * dzBar f (z - t)) volume z]
    refine integral_congr_ae ?_
    filter_upwards [(countable_singleton z).ae_notMem volume] with u hu
    simp only [sub_sub_cancel]
    rw [hΦd u hu, mul_comm]
  ·
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    have hfi : Integrable f := h.continuous.integrable_of_hasCompactSupport hc
    set C := ∫ t, ‖f t‖ with hC
    have hbound : ∀ z : ℂ, R + 1 < ‖z‖ → ‖v z‖ ≤ (π * (‖z‖ - R))⁻¹ * C := by
      intro z hz
      rw [hv, convolution_eq_swap, hC, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Eventually.of_forall fun t => ?_)
      simp only [L, ContinuousLinearMap.mul_apply', norm_mul]
      by_cases ht : f t = 0
      · simp [ht]
      have htR : ‖t‖ ≤ R := by
        have := hR (subset_tsupport _ ht); simpa using this
      rw [Plane_K_norm]
      have h1 : ‖z‖ - R ≤ ‖z - t‖ := by have := norm_sub_norm_le z t; linarith
      have h2 : 0 < ‖z‖ - R := by linarith
      rw [mul_inv]
      gcongr
    have hg : Tendsto (fun z : ℂ => (π * (‖z‖ - R))⁻¹ * C) (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ => π * (‖z‖ - R)) (cocompact ℂ) atTop := by
        have := (tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul_atTop Real.pi_pos
        simpa [sub_eq_add_neg] using this
      simpa using (tendsto_inv_atTop_zero.comp h1).mul_const C
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (R + 1)] with z hz using hbound z hz

end AbcNumberFields.Torelli
