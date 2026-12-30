import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpKernels

open scoped Classical

namespace GeneralLinearForms.Proofs₂.GodementClass
open GeneralLinearForms.ArchimedeanModels

theorem main : InvariantSpaceCommonCharacter → GodementBoundForKernelsAtInfinity → GodementBoundForComplexKernels := by
  intro oW godW k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 ρ hμ hU
  obtain ⟨u, hu⟩ := oW k f M 𝒰 hU
  obtain ⟨N₀, hN⟩ := godW k 𝕜 μ ι A f.n M u ρ hμ f.pos
  refine ⟨N₀, fun F hF => ?_⟩
  obtain ⟨C, hC⟩ := hN F hF
  exact ⟨C, fun v hv g => hC v (hu v hv) g⟩

end GeneralLinearForms.Proofs₂.GodementClass
