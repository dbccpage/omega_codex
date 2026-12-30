import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerRecurrences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.CommonRecurrence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation

theorem main : RecurrencesAndSeparation.St_rec → RecurrencesAndSeparation.St_min → RecurrencesAndSeparation.St_ext → RecurrencesAndSeparation.CommonRecurrenceRoots := by
  intro rec mn ext k _ _ _ _ v f φ ϖ hϖ hφ hfix
  obtain ⟨L₀, hL₀, h0⟩ := rec k v f φ ϖ hϖ hφ
  obtain ⟨L, hL, hrec, hroot⟩ := mn {y : G k f.n // gv v y = 1} (fun y => sq v 1 ϖ φ y.1) L₀ hL₀ (fun i j => h0 i.1 i.2 j)
  refine ⟨L, hL, fun y hy j => hrec ⟨y, hy⟩ j, fun α hα h => ?_⟩
  obtain ⟨P, hP, ⟨i, hi⟩⟩ := hroot α h
  exact ext k v 1 f φ α ϖ P hα hϖ hφ hfix (fun y hy j => hP ⟨y, hy⟩ j) ⟨i.1, i.2, hi⟩

end GeneralLinearForms.Proofs₂.CommonRecurrence
