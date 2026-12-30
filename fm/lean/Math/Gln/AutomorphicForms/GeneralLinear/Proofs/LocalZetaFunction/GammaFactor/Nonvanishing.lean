import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

theorem eig {k : Type} [Field k] [NumberField k] {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : Eigen f := by
  obtain ⟨_, hs, _⟩ := h
  exact hs.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩

theorem main : LocalFunctionalEquationEigenform → CoefficientsNotAllZero := by
  intro h k _ _ _ _ v μ _ f c φ hg hc
  exact (h k v μ f c 1 (eig hc) hg).1

end GeneralLinearForms.Proofs₂.LocalGammaNonvanishing
