import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassJointEigenforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem main : KernelsHeckeCharacters.JointHeckeEigenformExists → ClassicalMaassForms.BoundedCuspidalSpaceFiniteDim → ClassicalMaassForms.BoundedLevelSubspaceStable → ClassicalMaassForms.StableSpaceHasEigenform := by
  intro he hf hs k _ _ _ _ n M P Φ hn hM hP U hU hb hΦ hΦP h0
  obtain ⟨E, hE, hE2⟩ := hs k n M P hM hP
  have fd : FiniteDimensional ℂ E := hf k n E hn U hU fun φ hφ =>
    ⟨((hE φ).1 hφ).1.1, ((hE φ).1 hφ).1.2.1, hb φ ((hE φ).1 hφ).1 ((hE φ).1 hφ).2⟩
  have ne : E ≠ ⊥ := fun h => h0 ((Submodule.mem_bot ℂ).1 (h ▸ (hE Φ).2 ⟨hΦ, hΦP⟩))
  obtain ⟨φ, hφ, hc, hsat⟩ := he k n hn M E fd ne hM (fun φ hφ => ((hE φ).1 hφ).1) hE2
  exact ⟨φ, ((hE φ).1 hφ).2, hc, ((hE φ).1 hφ).1.2.1, ((hE φ).1 hφ).1.2.2, hsat⟩

end GeneralLinearForms.Proofs₂.MaassJointEigenforms
