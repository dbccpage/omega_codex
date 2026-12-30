import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FiniteDimension

namespace GeneralLinearForms.Proofs₂.ClassPreservationIteratedConvolution
open GeneralLinearForms.ArchimedeanModels

theorem main : IntegrableKernelPreservesClass → KernelOperatorPreservesClass := by
  intro h k _ _ _ _ 𝕜 _ _ _ μ ι _ A f i F hμ hF w hw
  exact h k 𝕜 μ ι A f i F hμ hF.1 (by simpa using hF.2 0) w hw

end GeneralLinearForms.Proofs₂.ClassPreservationIteratedConvolution
