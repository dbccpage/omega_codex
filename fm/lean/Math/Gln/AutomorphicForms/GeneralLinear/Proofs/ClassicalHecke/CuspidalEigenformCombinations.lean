import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalEigenformCombinations
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms

theorem main : ClassicalMaassForms.BoundedCuspidalSpaceFiniteDim → ClassicalMaassForms.BoundedLevelSubspaceStable → ClassicalHecke.HeckeEigenformsSpanFiniteDim → ClassicalHecke.StableSpaceSpannedByEigenforms := by
  intro hfd hspc heig k _ _ _ _ n M P Φ hn hMd hStb U hU hn2 hVM hP
  obtain ⟨E, hE, hcl⟩ := hspc k n M P hMd hStb
  have fd : FiniteDimensional ℂ E := hfd k n E hn U hU
    (fun φ hφ => ⟨((hE φ).1 hφ).1.1, ((hE φ).1 hφ).1.2.1, hn2 φ ((hE φ).1 hφ).1 ((hE φ).1 hφ).2⟩)
  have h := heig k n hn M E fd hMd (fun φ hφ => ((hE φ).1 hφ).1) hcl ((hE Φ).2 ⟨hVM, hP⟩)
  refine Submodule.span_mono ?_ h
  rintro φ ⟨h1, h2, h3⟩
  exact ⟨((hE φ).1 h1).1, ((hE φ).1 h1).2, h2, h3⟩

end GeneralLinearForms.Proofs₂.CuspidalEigenformCombinations
