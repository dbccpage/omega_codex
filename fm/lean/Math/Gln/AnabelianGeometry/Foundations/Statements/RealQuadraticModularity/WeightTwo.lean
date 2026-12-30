import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.TraceSystem

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def TraceSystemWeightTwoModular : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')), RealQuadraticChain W W' ∧
    2 ≤ Module.finrank ℚ (Fx W') ∧ HasHolomorphicTraceSeries W W' r

def WeightTwoModularityReduction : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → Mx → Ce → ModularityOfModularSeries → FrobeniusTraceSystemCondition → LevelOneSeriesFromCoprimeSeries → FiniteIndexToCongruenceModularity → S0 → LA → IdealRecurrenceTwoAdicProperty → HilbertQuasimodularForms.FiniteIndexModularityCriterion → TraceSystemWeightTwoModular

end RealQuadraticModularity
end G
end PadicSections
