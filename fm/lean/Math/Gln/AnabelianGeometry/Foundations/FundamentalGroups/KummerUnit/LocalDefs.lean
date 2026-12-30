import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

def TowerClosedUnderLthRoots : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ f : maximalProLExtension k L A l, ∃ y : maximalProLExtension k L A l, y ^ l = f

def StabilizerMovesRootOfOrderCoprime : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (W : fullTowerPlace k L A l) (V : layerPlace H) (t f : fixedLayer H) (y : maximalProLExtension k L A l) (m : ℤ),
      liesOverLayerPlace H W V → IsUnif V t → f ≠ 0 → y ^ l = (f : maximalProLExtension k L A l) →
      V.1.valuation f = V.1.valuation t ^ m → ¬ (l : ℤ) ∣ m →
      ∃ g ∈ H, g ∈ twStab W ∧ g y ≠ y

def OrderCoprimeOfStabilizerMovesRoot : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (W : fullTowerPlace k L A l) (V : layerPlace H) (t f : fixedLayer H) (y : maximalProLExtension k L A l) (m : ℤ),
      liesOverLayerPlace H W V → IsUnif V t → f ≠ 0 → y ^ l = (f : maximalProLExtension k L A l) →
      V.1.valuation f = V.1.valuation t ^ m →
      ∀ g ∈ H, g ∈ twStab W → g y ≠ y → ¬ (l : ℤ) ∣ m

def LayerFunctionHasOrder : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (V : layerPlace H) (t f : fixedLayer H), IsUnif V t → f ≠ 0 →
      ∃ m : ℤ, V.1.valuation f = V.1.valuation t ^ m

def UniformizerNeZero : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (V : HPlace K F) (t : F), IsUnif V t → t ≠ 0

end G
end PadicSections

end
