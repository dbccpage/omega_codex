import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

abbrev fixedLayer (H : Subgroup (fullTowerGaloisGroup k L A l)) : IntermediateField L (maximalProLExtension k L A l) :=
  IntermediateField.fixedField H

abbrev layerPlace (H : Subgroup (fullTowerGaloisGroup k L A l)) : Type :=
  HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)

def liesOverLayerPlace (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l) (V : layerPlace H) : Prop :=
  W.1.comap (fixedLayer H).val.toRingHom = V.1

abbrev partnerSubgroup₂ (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    Subgroup (fullTowerGaloisGroup k' L' A' l) :=
  H.map al.toMonoidHom

def towerConjSubgroup (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) : Subgroup (fullTowerGaloisGroup k L A l) :=
  H.map (MulAut.conj g).toMonoidHom

abbrev proLTowerConstant (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (c : k) : maximalProLExtension k L A l :=
  algebraMap L _ (algebraMap k L c)

def isCompatiblePrimitiveRoots {k : Type} [Field k] (l : ℕ) (z : ℕ → k) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

def TowerKummerRelation (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (S : Subgroup (fullTowerGaloisGroup k L A l)) (a : ℕ) (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l) : Prop :=
  f ≠ 0 ∧ f' ≠ 0 ∧ ∀ g ∈ S, ∀ (y : maximalProLExtension k L A l) (y' : maximalProLExtension k' L' A' l), y ^ (l ^ a) = f →
    y' ^ (l ^ a) = f' → ∀ i : ℕ, g y = proLTowerConstant k L A l (z a) ^ i * y →
      al g y' = proLTowerConstant k' L' A' l (z' a) ^ i * y'

def TowerKummerRelationProps (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k') : Prop :=
  isCompatiblePrimitiveRoots l z ∧ isCompatiblePrimitiveRoots l z' ∧
  ∀ S : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (S : Set (fullTowerGaloisGroup k L A l)) → ∀ a : ℕ,
    (∀ f ∈ fixedLayer S, f ≠ 0 → ∃ f' ∈ fixedLayer (partnerSubgroup₂ al S), TowerKummerRelation al z z' S a f f') ∧
    (∀ f' ∈ fixedLayer (partnerSubgroup₂ al S), f' ≠ 0 → ∃ f ∈ fixedLayer S, TowerKummerRelation al z z' S a f f') ∧
    (∀ f₁ ∈ fixedLayer S, ∀ f₂ ∈ fixedLayer S, ∀ f₁' ∈ fixedLayer (partnerSubgroup₂ al S), ∀ f₂' ∈ fixedLayer (partnerSubgroup₂ al S),
      TowerKummerRelation al z z' S a f₁ f₁' → TowerKummerRelation al z z' S a f₂ f₂' →
        TowerKummerRelation al z z' S a (f₁ * f₂) (f₁' * f₂')) ∧
    (∀ f ∈ fixedLayer S, ∀ f' ∈ fixedLayer (partnerSubgroup₂ al S), TowerKummerRelation al z z' S a f f' →
      ((∃ c ∈ fixedLayer S, c ^ (l ^ a) = f) ↔ (∃ c' ∈ fixedLayer (partnerSubgroup₂ al S), c' ^ (l ^ a) = f'))) ∧
    (∀ f f', TowerKummerRelation al z z' S (a + 1) f f' → TowerKummerRelation al z z' S a f f') ∧
    (∀ (ga : fullTowerGaloisGroup k L A l), ∀ f ∈ fixedLayer S, ∀ f', TowerKummerRelation al z z' S a f f' →
      TowerKummerRelation al z z' (towerConjSubgroup ga S) a (ga f) (al ga f'))

def TowerPlaceMatchingProps (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) : Prop :=
  (∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ W W₂ : fullTowerPlace k L A l,
    (W.1.comap (fixedLayer H).val.toRingHom = W₂.1.comap (fixedLayer H).val.toRingHom ↔
      (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom =
        (be W₂).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom)) ∧
  (∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) l) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) l)) ∧
  ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∃ u : (ZMod l)ˣ,
    ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)), TowerKummerRelation al z z' H 1 f f' →
      ∀ (W : fullTowerPlace k L A l) (V : layerPlace H) (V' : layerPlace (partnerSubgroup₂ al H)) (t : fixedLayer H)
        (t' : fixedLayer (partnerSubgroup₂ al H)) (m m' : ℤ), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V' →
        IsUnif V t → IsUnif V' t' → V.1.valuation f = V.1.valuation t ^ m →
        V'.1.valuation f' = V'.1.valuation t' ^ m' → (m' : ZMod l) = (u : ZMod l) * m

def KeepsPrincipalDivisorsOnLayers (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) :
    Prop :=
  ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (D : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) (D' : HDiv (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))),
      (∀ (W : fullTowerPlace k L A l) (V : layerPlace H) (V' : layerPlace (partnerSubgroup₂ al H)), liesOverLayerPlace H W V →
        liesOverLayerPlace (partnerSubgroup₂ al H) (be W) V' → D V = D' V') →
      (D ∈ Prin (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) ↔
        D' ∈ Prin (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)))

def TowerLayerFieldMaps (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) :
    Prop :=
  ∃ th : ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → H.Normal →
      fixedLayer H →+* maximalProLExtension k' L' A' l,
    (∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x : fixedLayer H), th H hH hN x ∈ fixedLayer (partnerSubgroup₂ al H)) ∧
    (∀ H hH hN, ∀ y ∈ fixedLayer (partnerSubgroup₂ al H), ∃ x : fixedLayer H, th H hH hN x = y) ∧
    (∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (W : fullTowerPlace k L A l) (x : fixedLayer H), (x : maximalProLExtension k L A l) ∈ W.1 ↔ th H hH hN x ∈ (be W).1) ∧
    (∀ (H₁ H₂ : Subgroup (fullTowerGaloisGroup k L A l)) h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : fixedLayer H₂) (y : fixedLayer H₁),
      (x : maximalProLExtension k L A l) = y → ∃ c : k', th H₁ h₁ n₁ y = proLTowerConstant k' L' A' l c * th H₂ h₂ n₂ x) ∧
    (∀ (g : fullTowerGaloisGroup k L A l) (H : Subgroup (fullTowerGaloisGroup k L A l)) hH hN (x y : fixedLayer H), (y : maximalProLExtension k L A l) = g (x : maximalProLExtension k L A l) →
      ∃ c : k', al g (th H hH hN x) = proLTowerConstant k' L' A' l c * th H hH hN y)

end G
end PadicSections

end
