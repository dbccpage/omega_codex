import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.Symmetry
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def stabilizerIn₂ (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : Subgroup (fullTowerGaloisGroup k L A l) :=
  H ⊓ MulAction.stabilizer (fullTowerGaloisGroup k L A l) y

def isOntoLayerConstants (H : Subgroup (fullTowerGaloisGroup k L A l)) (k₀ : Type) [Field k₀] [Algebra k₀ (fixedLayer H)] :
    Prop :=
  ∀ x : fixedLayer H, x ∈ Set.range (algebraMap k₀ (fixedLayer H)) ↔ x ∈ fullTowerLayerConstants (fixedLayer H)

def liesOverLayerPlaceOfConstants (H : Subgroup (fullTowerGaloisGroup k L A l)) {k₀ : Type} [Field k₀] [Algebra k₀ (fixedLayer H)]
    (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)) : Prop :=
  W.1.comap (fixedLayer H).val.toRingHom = P.1

def upperLayerAlgebra {F E : IntermediateField L (maximalProLExtension k L A l)} (hle : F ≤ E) : Algebra F E :=
  (IntermediateField.inclusion hle).toRingHom.toAlgebra

def upperLayerConstantsAlgebra {F E : IntermediateField L (maximalProLExtension k L A l)} (hle : F ≤ E) : Algebra (fullTowerLayerConstants F) E :=
  ((IntermediateField.inclusion hle).toRingHom.comp (algebraMap (fullTowerLayerConstants F) F)).toAlgebra

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def poweredKummerRelation (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (a u : ℕ) : fixedLayer H → fixedLayer (partnerSubgroup₂ al H) → Prop :=
  fun f f' => TowerKummerRelation al z z' H a (f : maximalProLExtension k L A l) ((f' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l)

end

def LayerFieldHypotheses : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ : Type) [Field k₀] [Algebra k₀ (fixedLayer H)], isOntoLayerConstants H k₀ → SaCoreField p k₀ (fixedLayer H)

def LayerConstantsSurjective : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    fullTowerHypotheses p l k L A → ∀ (H H₁ : Subgroup (fullTowerGaloisGroup k L A l)) (hle : fixedLayer H ≤ fixedLayer H₁),
      @isOntoLayerConstants _ _ _ _ _ _ _ _ _ H₁ (fullTowerLayerConstants (fixedLayer H)) _ (upperLayerConstantsAlgebra hle)

def TowerHasPrimePowerRoots : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ (f : maximalProLExtension k L A l) (j : ℕ), ∃ y : maximalProLExtension k L A l, y ^ (l ^ j) = f

def KummerStepLayer : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (j : ℕ) (y : maximalProLExtension k L A l) (h : fixedLayer H), y ^ (l ^ j) = (h : maximalProLExtension k L A l) →
      IsOpen (stabilizerIn₂ H y : Set (fullTowerGaloisGroup k L A l)) ∧
      fixedLayer (stabilizerIn₂ H y) = IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y})

def LayerKummerStepPartner : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ (z : ℕ → k) (z' : ℕ → k'), towerPairHypotheses p l k L A k' L' A' al →
    isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ (j u : ℕ), ¬ (l : ℤ) ∣ u →
      ∀ (h : fixedLayer H) (h' : fixedLayer (partnerSubgroup₂ al H)),
        TowerKummerRelation al z z' H j (h : maximalProLExtension k L A l) ((h' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) →
      ∀ y : maximalProLExtension k L A l, y ^ (l ^ j) = (h : maximalProLExtension k L A l) →
        ∃ y' : maximalProLExtension k' L' A' l, y' ^ (l ^ j) = (h' : maximalProLExtension k' L' A' l) ∧
          fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H y)) = fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) y')

def LayerPlaceBijectionOverConstants : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    towerPairHypotheses p l k L A k' L' A' al → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
      [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))], isOntoLayerConstants H k₀ → isOntoLayerConstants (partnerSubgroup₂ al H) k₀' →
      ∃ β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)),
        ∀ (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)), liesOverLayerPlaceOfConstants H W P →
          liesOverLayerPlaceOfConstants (partnerSubgroup₂ al H) (be W) (β P)

def PartnerLayerGenusEq : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    towerPairHypotheses p l k L A k' L' A' al → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
      [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))], isOntoLayerConstants H k₀ → isOntoLayerConstants (partnerSubgroup₂ al H) k₀' →
        ∃ g : ℤ, HasRiemannRochGenus k₀ (fixedLayer H) g ∧ HasRiemannRochGenus k₀' (fixedLayer (partnerSubgroup₂ al H)) g

def PoweredKummerRelationExists : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    p ≠ 2 → towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
      [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))], isOntoLayerConstants H k₀ → isOntoLayerConstants (partnerSubgroup₂ al H) k₀' →
      ∀ β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)),
        (∀ (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)), liesOverLayerPlaceOfConstants H W P →
          liesOverLayerPlaceOfConstants (partnerSubgroup₂ al H) (be W) (β P)) →
        ∀ a : ℕ, ∃ u : ℕ, ¬ (l : ℤ) ∣ u ∧ IsKummerRelation (l ^ a) β (poweredKummerRelation al z z' H a u)

def GoodTriplesMatched : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l), ∀ (z : ℕ → k) (z' : ℕ → k') (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    p ≠ 2 → towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (k₀ k₀' : Type) [Field k₀] [Field k₀'] [Algebra k₀ (fixedLayer H)]
      [Algebra k₀' (fixedLayer (partnerSubgroup₂ al H))], isOntoLayerConstants H k₀ → isOntoLayerConstants (partnerSubgroup₂ al H) k₀' →
      ∀ β : HPlace k₀ (fixedLayer H) ≃ HPlace k₀' (fixedLayer (partnerSubgroup₂ al H)),
        (∀ (W : fullTowerPlace k L A l) (P : HPlace k₀ (fixedLayer H)), liesOverLayerPlaceOfConstants H W P →
          liesOverLayerPlaceOfConstants (partnerSubgroup₂ al H) (be W) (β P)) →
        ∀ a u : ℕ, p < l ^ a → ¬ (l : ℤ) ∣ u → IsKummerRelation (l ^ a) β (poweredKummerRelation al z z' H a u) →
        ∀ (A₀ B₀ D : HDiv k₀ (fixedLayer H)) (D' : HDiv k₀' (fixedLayer (partnerSubgroup₂ al H)))
          (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)), IsReducedPair A₀ B₀ →
          IsDivOf _ _ f (A₀ - B₀ + ((l ^ a : ℕ) : ℤ) • D) → poweredKummerRelation al z z' H a u f f' →
          IsDivOf _ _ f' (divisorEquivOfPlaceEquiv β A₀ - divisorEquivOfPlaceEquiv β B₀ + ((l ^ a : ℕ) : ℤ) • D') →
            (NoExactFormTriple p l (l ^ a) A₀ B₀ D ↔ NoExactFormTriple p l (l ^ a) (divisorEquivOfPlaceEquiv β A₀) (divisorEquivOfPlaceEquiv β B₀) D')

end G
end PadicSections

end
