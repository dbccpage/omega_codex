module
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.HolomorphicRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace AbcNumberFields.Preliminaries₃

theorem smoothRing.exists_localInverse {ι : Type} [Fintype ι] [DecidableEq ι] {U : TopologicalSpace.Opens (ι → ℂ)}
    (f : ι → smoothRing U) (x₀ : U) (h : (smoothRing.jacobian f).1 x₀ ≠ 0) :
    ∃ (r : ℝ) (ψ : (ι → ℂ) → ι → ℂ), 0 < r ∧ DifferentiableOn ℂ ψ (Metric.ball (fun i => (f i).1 x₀) r) ∧
      ψ (fun i => (f i).1 x₀) = x₀.1 ∧ ∀ v ∈ Metric.ball (fun i => (f i).1 x₀) r,
        ∃ hv : ψ v ∈ U, ∀ i, (f i).1 ⟨ψ v, hv⟩ = v i := by
  let F : (ι → ℂ) → ι → ℂ := fun x i => smoothRing.extend (f i) x
  have hFU : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) F U := contDiffOn_pi.2 fun i => smoothRing.contDiffOn_extend (f i)
  have hF1 : ContDiffAt ℂ 1 F x₀ := (hFU.contDiffAt (U.isOpen.mem_nhds x₀.2)).of_le (by exact_mod_cast le_top)
  have hdiff : ∀ i, DifferentiableAt ℂ (smoothRing.extend (f i)) x₀ :=
    fun i => smoothRing.differentiableAt_extend (f i) x₀.2
  have hdet : LinearMap.det (fderiv ℂ F x₀ : (ι → ℂ) →ₗ[ℂ] ι → ℂ) ≠ 0 := by
    rw [smoothRing.jacobian_apply] at h
    rw [← LinearMap.det_toMatrix']
    convert h using 2
    ext s t
    simp [LinearMap.toMatrix'_apply, F, fderiv_pi hdiff]
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ := (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = fderiv ℂ F x₀ := rfl
  have hF' : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := by
    rw [he]
    exact (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have hs : HasStrictFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x₀ := hF1.hasStrictFDerivAt' hF' one_ne_zero
  have hψ1 : ContDiffAt ℂ 1 (hs.localInverse F e x₀) (F x₀) := hF1.to_localInverse hF' one_ne_zero
  have hx₀ : F x₀ = fun i => (f i).1 x₀ := funext fun i => smoothRing.extend_coe (f i) x₀
  have hU : hs.localInverse F e x₀ ⁻¹' U ∈ nhds (F x₀) := by
    apply hs.localInverse_continuousAt.preimage_mem_nhds
    rw [hs.localInverse_apply_image]
    exact U.isOpen.mem_nhds x₀.2
  have hev : ∀ᶠ y in nhds (F x₀), DifferentiableAt ℂ (hs.localInverse F e x₀) y ∧
      hs.localInverse F e x₀ y ∈ U ∧ F (hs.localInverse F e x₀ y) = y := by
    filter_upwards [hψ1.eventually (by simp), hs.eventually_right_inverse, hU] with y h₁ h₂ h₃
    exact ⟨h₁.differentiableAt one_ne_zero, h₃, h₂⟩
  rw [hx₀] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hs.localInverse F e x₀, hr, fun y hy => (hball y hy).1.differentiableWithinAt, ?_,
    fun v hv => ⟨(hball v hv).2.1, fun i => ?_⟩⟩
  · rw [← hx₀]
    exact hs.localInverse_apply_image
  · rw [← smoothRing.extend_coe]
    exact congrFun (hball v hv).2.2 i

end AbcNumberFields.Preliminaries₃
