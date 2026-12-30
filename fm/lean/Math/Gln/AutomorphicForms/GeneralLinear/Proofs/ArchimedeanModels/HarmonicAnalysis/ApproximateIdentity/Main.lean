import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinTransforms

namespace GeneralLinearForms.Proofs₂.ArchimedeanApproximationBound
open GeneralLinearForms.ArchimedeanModels

theorem main : NormalisedApproximateUnits → KernelUniformApproximation := by
  intro h k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hU v hv ε hε
  obtain ⟨β, h1, _, h3⟩ := h k 𝕜 μ ι A f M 𝒰 hμ hU v hv ε hε
  exact ⟨β, h1, h3⟩

end GeneralLinearForms.Proofs₂.ArchimedeanApproximationBound
