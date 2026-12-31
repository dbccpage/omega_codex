import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders

noncomputable section

namespace PadicSections
namespace G

open B

def twUSet (k F : Type) [Field k] [Field F] [Algebra k F] (S : Set (HPlace k F)) (n : ℕ) :
    Set Fˣ :=
  {f | ∃ D : HDiv k F, IsDivOf k F (f : F) D ∧ ∀ V, V ∉ S → (n : ℤ) ∣ D V}

def layerPlaces₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    Set (HPlace k (towerLayerField H)) :=
  letI := layerConstantAlgebra H
  {V | ∃ V₀ ∈ S, V.1.comap (algebraMap L (towerLayerField H)) = V₀.1}

def IsLayerKummerCharacter {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (c : ℕ) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (f : towerLayerField H)
    (ch : H →* Multiplicative (ZMod (l ^ c))) : Prop :=
  ∀ (g : H) (y : twT k L A l S), y ^ (l ^ c) = (f : twT k L A l S) →
    (g : towerGaloisGroup₂ k L A l S) y =
      algebraMap L _ (algebraMap k L (z c)) ^ (Multiplicative.toAdd (ch g)).val * y

def TowerKummerTheoryAllProducts : Prop :=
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
      (∀ f g : towerLayerField H, ∀ ch ch', IsLayerKummerCharacter z c H f ch → IsLayerKummerCharacter z c H g ch' →
        IsLayerKummerCharacter z c H (f * g) (ch * ch')) ∧
      ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), ∀ ch, IsLayerKummerCharacter z c H f ch →
        ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
        ∀ V : HPlace k (towerLayerField H), W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1 →
          sdEval H ch (placeElement₂ H si 1) = ((PadicSections.K.HyperellipticPrincipalDivisors.ordAt ((f : towerLayerField H)) V : ℤ) : ZMod (l ^ c))

def LayerTowerEqTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerAmbientAlgebra H
      ∀ y : A, y ∈ twT k (towerLayerField H) A l (layerPlaces₂ H) ↔ y ∈ twT k L A l S

def FrobeniusOnCanonicalGenerator : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
      (∀ y : L, ∃ y' : L, ph (algebraMap L _ y) = algebraMap L _ y') →
      (∀ y : L, ∃ y' : L, ph.symm (algebraMap L _ y) = algebraMap L _ y') →
      (∀ a : ℕ, ph (algebraMap L _ (algebraMap k L (z a))) =
        algebraMap L _ (algebraMap k L (z a)) ^ Q) →
      ∀ (W : towerPlace k L A l S), W.1.comap ph.toRingHom = W.1 →
      ∀ si g, twCan z W si → twIsConj ph si g → g = si ^ Q

def InertiaGroupsSeparated : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    (∀ W : towerPlace k L A l S, twOverSet k L S _ W.1 → twStab W ≠ ⊥) ∧
    ∀ W W' : towerPlace k L A l S, twOverSet k L S _ W.1 → twOverSet k L S _ W'.1 → W ≠ W' →
      twStab W ⊓ twStab W' = ⊥

def CanonicalGeneratorConj : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ (W W' : towerPlace k L A l S) (g si : towerGaloisGroup₂ k L A l S), (∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) →
      twCan z W si → twCan z W' (g * si * g⁻¹)

def GenusTwoLeAscends : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S →
    ∀ H H' : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → H' ≤ H →
      IsOpen (H' : Set (towerGaloisGroup₂ k L A l S)) →
      letI := layerConstantAlgebra H
      letI := layerConstantAlgebra H'
      GenusGeTwo k (towerLayerField H) → GenusGeTwo k (towerLayerField H')

end G
end PadicSections

end
