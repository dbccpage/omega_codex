import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ExponentClassInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def WeakProductMembersTempered : Prop := ∀ (k : Type) [Field k] [NumberField k] (x c : Form k) (W : RealIsobaricSum k), Bdd x 0 → Bdd c 0 → IsWeakProduct x c W → ∀ i, W.x i = 0 ∧ Bdd (W.f i) 0

end GeneralLinearForms.IwahoriForms
