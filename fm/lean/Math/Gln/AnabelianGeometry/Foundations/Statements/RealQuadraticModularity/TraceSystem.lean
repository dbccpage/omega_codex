import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.RealQuadraticModularity.Basic

noncomputable section

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField

def N2a : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∀ (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')], RealQuadraticChain W W' → 2 ≤ Module.finrank ℚ (Fx W') →
    HasHolomorphicTraceSeries W W' r → ArisesFromEllipticCurve W r

def TraceSystemImplications : Prop := (N2 → N2a) ∧ (N2d → N2e → N2a)

def ModularityOfTraceSystemReduction : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → Mx → Ce → ModularityOfModularSeries → FrobeniusTraceSystemCondition → LevelOneSeriesFromCoprimeSeries → FiniteIndexToCongruenceModularity → S0 → LA → IdealRecurrenceTwoAdicProperty → HilbertQuasimodularForms.FiniteIndexModularityCriterion → N2a → TwoAdicTraceWeights.FixedFieldTwoAdicHypothesis

end RealQuadraticModularity
end G
end PadicSections
