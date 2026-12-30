import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.AdjointAdmissibility
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility

theorem main : LevelPreservingAnnihilation → WhittakerRays.LevelAnnihilatorDependsOnClass := by
  intro h k _ _ _ _ v f φ ψ M μ hφ hψ hμ hkeep hkill hψM
  have e : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  exact h k {v} f φ ψ M μ hφ hψ hμ (by rw [e]; exact hkeep) (by rw [e]; exact hkill) (by rw [e]; exact hψM)

end GeneralLinearForms.Proofs₂.AdjointAdmissibility
