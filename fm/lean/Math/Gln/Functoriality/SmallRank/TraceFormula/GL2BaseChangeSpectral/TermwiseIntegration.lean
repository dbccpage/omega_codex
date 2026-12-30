import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.FibrewiseSums
namespace CyclicBaseChange.E.S
theorem termwiseIntegration_of_whittaker_L1 (h : WhittakerL1Bound) : TermwiseIntegration := TermwiseIntegrationLemmas.termwiseIntegration_of_whittaker_L1_aux h
theorem lim (h : WhittakerL1Bound) : SpectralPassageToLimit := TermwiseIntegrationLemmas.lim' h
end CyclicBaseChange.E.S
