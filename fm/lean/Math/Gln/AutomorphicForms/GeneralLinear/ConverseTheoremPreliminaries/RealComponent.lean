import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def mx (x : ℝ) : ℝ := max x x⁻¹

def grA {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ) : Ad k →+* ℝ :=
  (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp pinf)

end GeneralLinearForms.ConverseTheoremPreliminaries
