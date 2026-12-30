import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaClassNonempty
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem main : ClassNonemptyWithParameters → EigenformClassNonempty := by
  intro H k _ _ _ f hf
  have hfin : {v : Pl k | ¬ ∃ a, Sat v f.φ a}.Finite := hf
  obtain ⟨φ, _, hφ, _⟩ := H k f hfin.toFinset (fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0) (fun v hv => by
    have h : ∃ a, Sat v f.φ a := by
      by_contra h
      exact hv (hfin.mem_toFinset.2 h)
    simp only [dif_pos h]
    exact h.choose_spec)
  exact ⟨φ, hφ⟩

end GeneralLinearForms.Proofs₂.LocalZetaClassNonempty
