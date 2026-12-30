import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable (k : Type) [Field k] [NumberField k]
def ProductsOffCofinalSets : Prop := ∀ S : Finset (Pl k), ∃ S' ⊇ S, ProductsExactOff S'

end GeneralLinearForms.GodementJacquet
