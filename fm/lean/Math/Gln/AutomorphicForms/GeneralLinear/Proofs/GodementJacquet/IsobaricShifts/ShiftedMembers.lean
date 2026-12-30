import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.UnitaryTensorNoShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

def xs (Y : RealIsobaricSum k) : Multiset (ℝ × Form k) := (Finset.univ : Finset (Fin Y.r)).val.map fun i => (-Y.x i, Y.f i)

lemma bind_univ {α : Type*} {r : ℕ} (g : Fin r → Multiset α) :
    (Finset.univ : Finset (Fin r)).val.bind g = ∑ i, g i := by
  simp [Multiset.bind, Multiset.join, Finset.sum]

end GeneralLinearForms.GodementJacquet.UnitaryTensorNoShift
