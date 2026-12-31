import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.ArchimedeanParameterAxioms

namespace GeneralLinearForms.Proofs₂
end GeneralLinearForms.Proofs₂

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def St_same : Prop := ∀ (k : Type) [Field k] [NumberField k] (x x' : Multiset (ℝ × Form k × Sys k)) (S : Finset (Pl k)), (∀ p ∈ x + x', Par p.2.1 S p.2.2) →
  (∀ᶠ v in cofinite, (x.bind fun p => (p.2.2 v).map (· * ((q v ^ p.1 : ℝ) : ℂ))) = x'.bind fun p => (p.2.2 v).map (· * ((q v ^ p.1 : ℝ) : ℂ))) →
  Multiset.Rel (fun p p' => p.1 = p'.1 ∧ Same p.2.1 p'.2.1) x x'

end GeneralLinearForms.GodementJacquet
