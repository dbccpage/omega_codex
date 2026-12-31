import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels

namespace GeneralLinearForms.Proofs₂.OrthogonalComplementPartFive
open GeneralLinearForms GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries MeasureTheory

theorem main : InvariantSpaceCommonCharacter → GodementBoundForAdelicKernels → GodementBoundForLevelKernels := by
  intro hW hG k _ _ _ f M 𝒰 α hCS hK
  obtain ⟨u, hu⟩ := hW k f M 𝒰 hCS
  obtain ⟨N₀, hN⟩ := hG k f.n M u (tsupport α) f.pos hK.cpt
  have hKC : IsComplexLevelKernel M (tsupport α) N₀ (fun y => (α y : ℂ)) := by
    refine ⟨Complex.continuous_ofReal.comp hK.cont, ?_, ?_, ?_, ?_⟩
    · intro y hy
      exact subset_tsupport _ (by simpa using hy)
    · intro y x hx
      have h1 : α (y * x) = α (x⁻¹ * y⁻¹) := by rw [← hK.inv (y * x), mul_inv_rev]
      have h2 : α (x * (x⁻¹ * y⁻¹)) = α (x⁻¹ * y⁻¹) := hK.lev x _ hx
      rw [mul_inv_cancel_left] at h2
      simp only [h1, ← h2, hK.inv]
    · intro y hy
      exact hK.fin y (by simpa using hy)
    · obtain ⟨C, δ, hδ, h⟩ := hK.dif N₀
      refine ⟨C, δ, hδ, fun x y hx => ?_⟩
      have := h x y hx
      have e : (∑ j ∈ Finset.range (N₀ + 1), (-1 : ℂ) ^ j * (N₀.choose j : ℂ) * (α ((jE x ^ j)⁻¹ * y) : ℂ))
          = ((∑ j ∈ Finset.range (N₀ + 1), (-1) ^ j * (N₀.choose j : ℝ) * α ((jE x ^ j)⁻¹ * y) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact this
  obtain ⟨C, hC⟩ := hN _ hKC
  exact ⟨C, fun v hv g => hC v (hu v hv) g⟩

end GeneralLinearForms.Proofs₂.OrthogonalComplementPartFive
