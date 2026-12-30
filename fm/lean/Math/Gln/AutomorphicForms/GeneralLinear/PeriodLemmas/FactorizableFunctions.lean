import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.PeriodLemmas
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}
def Fa (v : Pl k) (ω : GL (Fin n) (kv v) → ℂ) (P : G k n → ℂ) : Prop := ∀ h y, gv v h = 1 → P (h * finitePlaceEmbedding v y) = P h * ω y
end

end GeneralLinearForms.PeriodLemmas
