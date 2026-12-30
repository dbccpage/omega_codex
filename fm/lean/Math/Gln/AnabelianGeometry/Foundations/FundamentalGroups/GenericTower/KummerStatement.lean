import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

def TowerKummerTheory : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → ∀ c : ℕ,
      letI := layerConstantAlgebra H
      (∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∃ y : twT k L A l S,
        y ^ (l ^ c) = ((f : towerLayerField H) : twT k L A l S)) ∧
      (∀ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) →
        ∃ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), IsLayerKummerCharacter z c H f ch) ∧
      (∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c),
        (IsLayerKummerCharacter z c H f 1 ↔ f ∈ twPow (towerLayerField H) (l ^ c))) ∧
      (∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∃ ch : H →* Multiplicative (ZMod (l ^ c)),
        IsOpen (ch.ker : Set H) ∧ IsLayerKummerCharacter z c H f ch) ∧
      (∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∀ g ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c),
        ∀ ch ch', IsLayerKummerCharacter z c H (f : towerLayerField H) ch → IsLayerKummerCharacter z c H (g : towerLayerField H) ch' →
        IsLayerKummerCharacter z c H ((f : towerLayerField H) * (g : towerLayerField H)) (ch * ch')) ∧
      ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∀ ch, IsLayerKummerCharacter z c H f ch →
        ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
        ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
          sdEval H ch (placeElement₂ H si 1) = ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) V : ℤ) : ZMod (l ^ c))


end G
end PadicSections

end
