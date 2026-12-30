import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation

namespace GeneralLinearForms.Proofs₂.PoissonTwistedGodementJacquet
open GeneralLinearForms.ArchimedeanModels

theorem main : PoissonGodementJacquetEquationNonzeroL → PoissonTwistedGodementJacquetEquation := by
  intro h k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 M₀ T a hμ hE hP hM hU hS
  obtain ⟨j₀, hj⟩ := h k 𝕜 μ ι A f M 𝒰 M₀ T a hμ hE hP hM hU hS
  refine ⟨j₀, fun j hjj χ hχ => ?_⟩
  obtain ⟨c, b, σ, hc, hr⟩ := hj j hjj χ hχ
  refine ⟨c, b, σ, hc, fun Ψ v hv v' hv' => ?_⟩
  obtain ⟨I, hI, hs⟩ := hr Ψ v hv v' hv'
  refine ⟨I, hI, fun s hσ => ?_⟩
  obtain ⟨L, L', h1, _, h2⟩ := hs s hσ
  exact ⟨L, L', h1, h2⟩

end GeneralLinearForms.Proofs₂.PoissonTwistedGodementJacquet
