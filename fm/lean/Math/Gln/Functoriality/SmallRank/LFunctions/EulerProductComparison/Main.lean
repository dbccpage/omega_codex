import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
namespace BaseChangeAndInduction
theorem gammaComparison_all : AutomorphicTensorProduct.Sep ∧ AutomorphicTensorProduct.SupportCharsFromGamma ∧ (RankinSelbergTheory.GlobalFunctionalEquation₂ → RankinSelbergTheory.Part → Glob → GammaComparisonOverExtensions ∧ AutomorphicTensorProduct.GammaComparisonOfEqualSatake ∧ GammaComparisonNonunitary) ∧
    (GammaComparisonOverExtensions → Glob → G1I ∧ (P1 → G1B)) ∧ (Glob → LocalExponentBounds → G1L) ∧ (SimpleTraceFormula.I1 → I1c) :=
  ⟨sep, supportCharsFromGamma_holds, fun a b c => ⟨gammaComparisonOverExtensions_of_functionalEquation a b c, gammaComparison_oneField_of_functionalEquation a b c, gammaComparisonNonunitary_of_functionalEquation a b c⟩, fun a b => ⟨g1I a b, g1B a b⟩, g1L, i1c⟩
end BaseChangeAndInduction
