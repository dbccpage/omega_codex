import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli.Abel.WeylCauchyKernel.CauchyKernel

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

theorem integral_mul_dzBar_eq_neg {u θ : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (hθ : ContDiff ℝ 1 θ)
    (hc : HasCompactSupport θ) : ∫ z, u z * dzBar θ z = -∫ z, dzBar u z * θ z := by
  have hdu : Continuous (dzBar u) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_dzBar (n := 0) (by simpa using hu.contDiffAt)).continuousAt
  have hdθ : Continuous (dzBar θ) := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_dzBar (n := 0) (by simpa using hθ.contDiffAt)).continuousAt
  have hsθ : HasCompactSupport (dzBar θ) := hc.mono' fun x hx => by
    by_contra h'; exact hx (dzBar_eq_zero_of_notMem_tsupport h')
  have h1 : Integrable fun z => dzBar u z * θ z :=
    (hdu.mul hθ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have h2 : Integrable fun z => u z * dzBar θ z :=
    (hu.continuous.mul hdθ).integrable_of_hasCompactSupport hsθ.mul_left
  have h0 := integral_dzBar_eq_zero (f := fun z => u z * θ z) (hu.mul hθ) hc.mul_left
  have he : (fun z => dzBar (fun z => u z * θ z) z) = fun z => dzBar u z * θ z + u z * dzBar θ z := by
    funext z
    exact dzBar_mul ((hu.differentiable one_ne_zero) z) ((hθ.differentiable one_ne_zero) z)
  rw [he, integral_add h1 h2] at h0
  linear_combination h0

theorem contDiff_integral_kernel_mul {ψ : ℂ → ℂ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (fun w => ∫ z, PlaneK (w - z) * ψ z) := by
  have e : (fun w => ∫ z, PlaneK (w - z) * ψ z) =
      convolution PlaneK ψ (ContinuousLinearMap.mul ℝ ℂ) volume := by
    funext w; rw [convolution_eq_swap]; rfl
  rw [e]
  exact hc.contDiff_convolution_right _ locallyIntegrable_cauchyKernel h

theorem dzBar_integral_cauchyKernel_mul {ψ : ℂ → ℂ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (w : ℂ) :
    dzBar (fun w => ∫ z, PlaneK (w - z) * ψ z) w = ψ w := by
  set L := ContinuousLinearMap.mul ℝ ℂ
  have e : (fun w => ∫ z, PlaneK (w - z) * ψ z) = convolution PlaneK ψ L volume := by
    funext w; rw [convolution_eq_swap]; rfl
  rw [e]
  set v : ℂ → ℂ := convolution PlaneK ψ L volume with hv
  have h1 : ContDiff ℝ 1 ψ := h.of_le (by simp)
  have hge : ∀ e : ℂ, Continuous fun x => fderiv ℝ ψ x e := fun e =>
    (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : ∀ e : ℂ, HasCompactSupport fun x => fderiv ℝ ψ x e := fun e => hc.fderiv_apply (𝕜 := ℝ) e
  have hD := hc.hasFDerivAt_convolution_right L locallyIntegrable_cauchyKernel h1 w
  have hfd : ∀ e : ℂ, fderiv ℝ v w e = ∫ t, PlaneK t * fderiv ℝ ψ (w - t) e := by
    intro e
    rw [hD.fderiv]
    have hint : Integrable fun t => (L.precompR ℂ) (PlaneK t) (fderiv ℝ ψ (w - t)) :=
      (hc.fderiv (𝕜 := ℝ)).convolutionExists_right (L.precompR ℂ) locallyIntegrable_cauchyKernel
        (h1.continuous_fderiv one_ne_zero) w
    rw [convolution_def, ContinuousLinearMap.integral_apply hint]
    rfl
  have hdz : dzBar v w = ∫ t, PlaneK t * dzBar ψ (w - t) := by
    simp only [dzBar]
    rw [hfd 1, hfd I, ← integral_const_mul, ← integral_add (Plane_conv_int (hge 1) (hgc 1) w)
      ((Plane_conv_int (hge I) (hgc I) w).const_mul I), ← integral_div]
    congr 1; funext t; ring
  rw [hdz]
  set Φ : ℂ → ℂ := fun u => ψ u * PlaneK (w - u) with hΦ
  have hKd : ∀ u, u ≠ w → DifferentiableAt ℂ (fun u => PlaneK (w - u)) u := fun u hu => by
    unfold PlaneK
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).inv
      (by simp [Real.pi_ne_zero, sub_eq_zero, Ne.symm hu])
  have hΦc : ∀ u, u ≠ w → ContDiffAt ℝ 1 Φ u := fun u hu => by
    have hK : ContDiffAt ℝ 1 (fun u => PlaneK (w - u)) u := by
      unfold PlaneK
      exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).inv
        (by simp [Real.pi_ne_zero, sub_eq_zero, Ne.symm hu])
    exact h1.contDiffAt.mul hK
  have hΦd : ∀ u, u ≠ w → dzBar Φ u = dzBar ψ u * PlaneK (w - u) := fun u hu => by
    rw [dzBar_mul ((h1.differentiable one_ne_zero) u) ((hKd u hu).restrictScalars ℝ), dzBar_eq_zero_of_holomorphic (hKd u hu)]
    ring
  have hΦi : Integrable (dzBar Φ) := by
    have hcd : Continuous (dzBar ψ) := continuous_iff_continuousAt.2 fun x =>
      (contDiffAt_dzBar (n := 0) (by simpa using h1.contDiffAt)).continuousAt
    have hsd : HasCompactSupport (dzBar ψ) := hc.mono' fun u hu => by
      by_contra h'; exact hu (dzBar_eq_zero_of_notMem_tsupport h')
    have hi0 := (Plane_conv_int (G := dzBar ψ) hcd hsd w).comp_sub_left w
    refine hi0.congr ?_
    filter_upwards [(countable_singleton w).ae_notMem volume] with u hu
    rw [hΦd u hu, sub_sub_cancel, mul_comm]
  have hres : HasResC Φ w (-(ψ w) / π) := by
    refine hasResC_of_tendsto (eventually_nhdsWithin_of_forall fun u hu => (hΦc u hu).continuousAt) ?_
    have ht : Tendsto (fun u => -(ψ u) / π) (𝓝[≠] w) (𝓝 (-(ψ w) / π)) :=
      ((h.continuous.tendsto w).neg.div_const _).mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Φ, PlaneK]
    have h0' : w - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
    have h0 : u - w ≠ 0 := sub_ne_zero.2 hu
    field_simp
    ring
  have hpole := integral_dzBar_pole hΦc (hc.mul_right) hΦi hres
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show ψ w = ∫ u, dzBar Φ u by rw [hpole]; field_simp]
  rw [← integral_sub_left_eq_self (fun t => PlaneK t * dzBar ψ (w - t)) volume w]
  refine integral_congr_ae ?_
  filter_upwards [(countable_singleton w).ae_notMem volume] with u hu
  simp only [sub_sub_cancel]
  rw [hΦd u hu, mul_comm]

end AbcNumberFields.Torelli.Abel.WeylCauchyKernel.CauchyKernel
