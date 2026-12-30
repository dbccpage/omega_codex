import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem main : St_b1 → TwistedAsaiEulerProductOfLift → SatakeSystemGrowth := by
  intro h1 h2
  refine ⟨h1, fun k k' _ _ _ _ _ hfr => ?_⟩
  obtain ⟨S₀, h⟩ := h2 k k' hfr
  refine ⟨S₀, fun S₁ hS₁ κ l S₁' a hQ hO hcκ ha hra hcl => ?_⟩
  obtain ⟨u, hu⟩ := h S₁ hS₁ κ l S₁' a hQ hO hcκ ha hra hcl
  refine ⟨u, fun r R hr hR => ?_⟩
  obtain ⟨C, hC⟩ := hu r R hr hR
  refine ⟨C, fun S hS e he her ε => ?_⟩
  obtain ⟨H, hH, -⟩ := hC S hS e he her ε
  exact ⟨H, hH⟩

end GeneralLinearForms.Proofs₂.RankinSelbergGrowth
