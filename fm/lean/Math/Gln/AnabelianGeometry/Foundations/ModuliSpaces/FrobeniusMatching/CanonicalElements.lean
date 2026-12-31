import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.UniformizerRoots
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.QuotientMatch

namespace PadicSections
namespace G
namespace FrobeniusMatchingMonomialMatrix
open B HR LabelledCurveModuli FixedPointSeriesCongruence
noncomputable section
def K0g : Prop := ForAllLabelledCurvesDistinctPrimes fun _ l _ k _ X => ∀ (b : ℕ) (ζ : k), IsPrimitiveRoot ζ (l ^ b) → ∀ (D : Set (HPlace k X.L)), D.Nontrivial →
  ∀ rs : X.G →* towerGaloisGroup₂ k X.L X.A l D, Function.Surjective rs → (∀ σ t, ((rs σ t : twT k X.L X.A l D) : X.A) = σ (t : X.A)) →
  ∀ V ∈ D, rs '' X.Can (l ^ b) ζ V = {si | ∃ W : towerPlace k X.L X.A l D, W.1.comap (algebraMap X.L _) = V.1 ∧ FrattiniFrame.IsCanonicalGeneratorAtLevel l b ζ W si}
def CanonicalElementsMatchImplication : Prop := E0 → B1a → FrobeniusMatchPermutedLabels → K0g → B1l

end
end FrobeniusMatchingMonomialMatrix
end G
end PadicSections
