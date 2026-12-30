import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzFunctionSlice
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem lo0 : lo (0 : Fin l → Fin i → 𝕜) = 1 := by
  apply Units.ext
  have : (of (0 : Fin l → Fin i → 𝕜)) = 0 := rfl
  simp [lo, this, Matrix.fromBlocks_one]

theorem main : OpenCellBlockIdentities → SchwartzTranslateFourier → SliceLemmaAtZero → St_sl := by
  intro hcalg hftr hsl0 𝕜 _ _ _ μ hμ i l Ψ v
  obtain ⟨-, Ψ₂, -, -, h3, h4⟩ := hftr 𝕜 μ hμ.1 (i + l) (lo v) Ψ
  obtain ⟨X, hX1, hX2⟩ := hsl0 𝕜 μ hμ i l Ψ₂
  have hdet : (lo v).val.det = 1 := by
    have := ((hcalg 𝕜 i l 0 v).2 1 1).2.2.2.1
    have h := congrArg Units.val this
    simpa [dt, Matrix.GeneralLinearGroup.det] using h
  have e1 : ∀ (m₁ : Mx i 𝕜) u (m₂ : Mx l 𝕜), Ψ₂ (cL m₁ u 0 m₂) = Ψ (cL m₁ u v m₂) := by
    intro m₁ u m₂
    rw [h3]
    simp [cL, lo0]
  have e2 : ∀ (m₁ : Mx i 𝕜) u (m₂ : Mx l 𝕜), MatrixFourierTransform₂ μ Ψ₂ (cR m₁ u 0 m₂) = MatrixFourierTransform₂ μ Ψ (cR m₁ u v m₂) := by
    intro m₁ u m₂
    rw [h4, hdet]
    simp [cR, lo0, md]
  refine ⟨X, fun p => ?_, fun p => ?_⟩
  · have := hX1 p
    simp only [e1] at this
    exact this
  · have := hX2 p
    simp only [e2] at this
    exact this

end GeneralLinearForms.Proofs₂.SchwartzFunctionSlice
