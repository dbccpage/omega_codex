import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Complement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.AlgebraicityValuation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.DecompositionAlgebraicity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ResidueNormalization
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.Span
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem classZeroPrincipal_isAwayFromConstantTerms_M : N1 → M2 → W1 → ClassZeroPrincipal := fun hN h2 hW =>
  classZeroPrincipal_isAwayFromConstantTerms hN (productFromPrincipalDivisor_of2 (decompositionFromFunction_isAwayFromConstantTerms hN (positiveProductDecomposition_isAwayFromConstantTerms hN) (positiveComplementExists_isAwayFromConstantTerms hN hW)) (divisorOfProductFunction_isAwayFromConstantTerms hN h2))
theorem discDivisorClassComparison_isAwayFromConstantTerms_M : M1 → M2 → ModelConstantsStatement → M4 → N1 → W1 → DiscPointDifferenceSpan → DiscDivisorClassComparison := fun h1 h2 hc h4 hN hW hg =>
  discDivisorClassComparison_isAwayFromConstantTerms (discClassesSpan_isAwayFromConstantTerms hg) (principalDivisorClassZero_isAwayFromConstantTerms_M h1 h2 hc h4) (classZeroPrincipal_isAwayFromConstantTerms_M hN h2 hW)
end PadicSections.G.LocalCurveModels
