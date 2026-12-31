import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def RankinSelbergIntegrandIntegrable : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (X : Dat k m) (φ : G k m → ℂ), 0 < m → X.Bas → X.Dec → X.Van → Continuous φ → (∃ C, ∀ h, ‖φ h‖ ≤ C) → ∀ g ∈ Y1 X.S, ∀ σ : ℝ,
  Integrable (fun h => X.Φ (uh h * g) * φ h * exp (σ * lnd h)) (qm k m m)

end GeneralLinearForms.EigenvectorFromZeros
