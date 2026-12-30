import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms

namespace GeneralLinearForms.Proofs₂.AdmissibilityConvolutionOperators
open GeneralLinearForms.ArchimedeanModels

theorem main : BumpIsDifferentiableKernel → AdjointOfDifferentiableKernel → IntegrableKernelOperatorBounded → BumpOperatorLinear := by
  intro kjc cks cjL k _ _ _ _ 𝕜 _ _ _ μ ι _ A n i β hμ hβ c φ ψ
  obtain ⟨ρ, hρ⟩ := kjc 𝕜 n β hβ
  have hKM := (cks 𝕜 μ n 0 ρ _ hμ (hρ ρ le_rfl 0)).2
  exact (cjL k 𝕜 μ ι A n i _ hμ hKM.1 (by simpa using hKM.2 0)).2.1 c φ ψ

end GeneralLinearForms.Proofs₂.AdmissibilityConvolutionOperators
