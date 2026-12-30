import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamSquareZero.RightDerivativeSmoothness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option autoImplicit false
noncomputable section
open Filter Topology NormedSpace

namespace ArtinGaloisProofs.SmoothLocalLogarithm

theorem loc_log {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ∃ T : Set 𝔸, IsOpen T ∧ (1 : 𝔸) ∈ T ∧ ∃ L : 𝔸 → 𝔸,
      (∀ a ∈ T, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L a) ∧ ∀ a ∈ T, exp (L a) = a := by
  have hf := ArtinGaloisProofs.DerivationBracketCommutator.contDiff_exp_banachAlgebra (𝔸 := 𝔸) ((⊤ : ℕ∞) : WithTop ℕ∞)
  have h0 := ArtinGaloisProofs.DerivationBracketCommutator.hasStrictFDerivAt_exp_zero_refl (𝔸 := 𝔸)
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  let e := (hf.contDiffAt (x := 0)).toOpenPartialHomeomorph exp h0.hasFDerivAt hn
  have he : ∀ y, e y = exp y := fun _ => rfl
  have hs : (0 : 𝔸) ∈ e.source := (hf.contDiffAt (x := 0)).mem_toOpenPartialHomeomorph_source h0.hasFDerivAt hn
  have ht : (1 : 𝔸) ∈ e.target := by
    have := e.map_source hs
    rwa [he, exp_zero] at this
  have hs1 : e.symm 1 = 0 := by
    have := e.left_inv hs
    rwa [he, exp_zero] at this
  let V : Set 𝔸 := fderiv ℝ (exp : 𝔸 → 𝔸) ⁻¹' Set.range ((↑) : (𝔸 ≃L[ℝ] 𝔸) → 𝔸 →L[ℝ] 𝔸)
  have hVo : IsOpen V := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  refine ⟨e.target ∩ e.symm ⁻¹' V, e.isOpen_inter_preimage_symm hVo, ⟨ht, ?_⟩, e.symm, ?_, ?_⟩
  · show fderiv ℝ (exp : 𝔸 → 𝔸) (e.symm 1) ∈ Set.range _
    rw [hs1]
    exact ⟨ContinuousLinearEquiv.refl ℝ 𝔸, h0.hasFDerivAt.fderiv.symm⟩
  · rintro a ⟨ha, hv⟩
    obtain ⟨L', hL'⟩ := hv
    refine e.contDiffAt_symm ha (f₀' := L') ?_ hf.contDiffAt
    have hd := ((hf.differentiable hn) (e.symm a)).hasFDerivAt
    rw [← hL'] at hd
    exact hd
  · rintro a ⟨ha, -⟩
    exact e.right_inv ha

theorem glue {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (G0 : E → ℂ) (hG : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G0 z)
    {z : E} (hz : z ∈ U) : ∃ F : E → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ F =ᶠ[𝓝 z] G0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z hz
  let c : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun M => c M • G0 M, contDiff_iff_contDiffAt.2 fun M => ?_, ?_⟩
  · by_cases hM : M ∈ U
    · exact (c.contDiff.contDiffAt).smul (hG M hM)
    · have ht : M ∉ tsupport c := by
        rw [c.tsupport_eq]
        intro h
        exact hM (hb (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith) h))
      rw [notMem_tsupport_iff_eventuallyEq] at ht
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ht] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
  · filter_upwards [c.eventuallyEq_one] with y hy
    simp only [Pi.one_apply] at hy
    simp [hy]

end ArtinGaloisProofs.SmoothLocalLogarithm
