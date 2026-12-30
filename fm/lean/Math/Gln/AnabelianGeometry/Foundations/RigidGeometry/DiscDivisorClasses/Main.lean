import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.MainOfGeneration
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimplePoleFunction
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem discPointDifferenceSpan_isAwayFromConstantTerms_M : M1 → M2 → M3 → ModelConstantsStatement → DiscPointDifferenceSpan := fun h1 h2 h3 hc =>
  discPointDifferenceSpan_isAwayFromConstantTerms h2 (twoPointFunctionExists_isAwayFromConstantTerms h2 hc (simplePoleFunctionExists_isAwayFromConstantTerms h1 h2 h3 hc))
theorem discExpansionEmbeddingProperty_of_parts : M1 → M2 → M3 → ModelConstantsStatement → M4 → N1 → W1 → DiscDivisorClassComparison := fun h1 h2 h3 hc h4 hN hW =>
  discDivisorClassComparison_isAwayFromConstantTerms_M h1 h2 hc h4 hN hW (discPointDifferenceSpan_isAwayFromConstantTerms_M h1 h2 h3 hc)
end PadicSections.G.LocalCurveModels
