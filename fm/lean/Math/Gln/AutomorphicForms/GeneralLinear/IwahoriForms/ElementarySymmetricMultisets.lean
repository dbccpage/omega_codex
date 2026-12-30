import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.FixedVectorEndomorphisms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def ExistsMultisetWithEsymm : Prop := ∀ (m : ℕ) (e : ℕ → ℂ), e 0 = 1 → ∃ b : Multiset ℂ, b.card = m ∧ ∀ i ≤ m, b.esymm i = e i

end GeneralLinearForms.IwahoriForms
