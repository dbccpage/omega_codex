import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.Existence₂
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ExistsBoundedPrincipalSeriesMap → PrincipalSeriesMapSmoothValues → PrincipalSeriesPairingNonzero → ExistsEquivariantMapToCuspForms := by
  intro pfu pfs pfn k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  obtain ⟨P, hb, h⟩ := pfu k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  obtain ⟨φ, hφ, v, hv, hne⟩ := pfn k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP
  have hs := pfs k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hU hV hP P hb fun φ hφ => (h φ hφ).2.2
  refine ⟨P, ⟨φ, hφ, fun h0 => hne ?_⟩, hb, fun φ hφ => ⟨(hV _).2 ⟨(h φ hφ).1, hs φ hφ⟩, (h φ hφ).2.2⟩⟩
  rw [(h φ hφ).2.1 v hv, h0]
  simp [ip]

end GeneralLinearForms.Proofs₂.Existence₂
