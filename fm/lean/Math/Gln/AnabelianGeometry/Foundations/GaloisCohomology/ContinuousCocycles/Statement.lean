import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

def ConditionalCocyclesFiniteDimConj : Prop := Br → CocyclesFiniteDimConjExists
def ConditionalTraceFormulaAsLSeries : Prop := Br → TraceFormulaAsLSeries
def ConditionalInvariantsDenominator : Prop := Br → InvariantsGiveDenominator
def ConditionalCorrespondencePullbackRep : Prop := Br → CorrespondencePullbackRep
def ConditionalPullbackNumeratorDvd : Prop := Br → PullbackNumeratorDvd
def NumeratorDvdOfConditionalParts : Prop := Br → ConditionalCocyclesFiniteDimConj → ConditionalTraceFormulaAsLSeries → PowerSumsDetermineSeries → ConditionalInvariantsDenominator → ConditionalCorrespondencePullbackRep → ConditionalPullbackNumeratorDvd → DivisibilityAlongTwoMaps

end AffineCurveCorrespondences
end G
end PadicSections
