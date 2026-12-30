import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G

open B

def twBase (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ l.Prime ∧ (l : k) ≠ 0

def GaloisTowerGroupIsProL : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    IsGalois L (twT k L A l S) ∧ CompactSpace (towerGaloisGroup₂ k L A l S) ∧
      TotallyDisconnectedSpace (towerGaloisGroup₂ k L A l S) ∧
      ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
        ∃ a : ℕ, N.index = l ^ a

def twParamOff (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (S : Set (HPlace k L)) (E : IntermediateField L A) : Prop :=
  ∀ W : ValuationSubring E, W ≠ ⊤ → (∀ c : k, algebraMap L E (algebraMap k L c) ∈ W) →
    ¬ twOverSet k L S E W → ∀ V : HPlace k L, W.comap (algebraMap L E) = V.1 →
    ∀ t : L, IsUnif V t → W.valuation (algebraMap L E t) < 1 ∧
      ∀ a : E, W.valuation a < 1 → W.valuation a ≤ W.valuation (algebraMap L E t)

def TowerUnramifiedOutside : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    (∀ E : IntermediateField L A, E ≤ twT k L A l S → FiniteDimensional L E →
      twUnramOff k L A S E ∧ twParamOff k L A S E) ∧
    (∀ W : towerPlace k L A l S, ¬ twOverSet k L S _ W.1 → twStab W = ⊥) ∧
    ∀ E : IntermediateField L A, FiniteDimensional L E → IsGalois L E →
      (twUnramOff k L A S E ↔ twParamOff k L A S E)

def TowerMonotoneRestrictionOnto : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' →
    twT k L A l S ≤ twT k L A l S' ∧
    ∀ g : towerGaloisGroup₂ k L A l S, ∃ g' : towerGaloisGroup₂ k L A l S', ∀ (y : twT k L A l S) (y' : twT k L A l S'),
      (y' : A) = (y : A) → ((g' y' : twT k L A l S') : A) = ((g y : twT k L A l S) : A)

def TowerTransitiveOnPlaces : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ W W' : towerPlace k L A l S, W.1.comap (algebraMap L _) = W'.1.comap (algebraMap L _) →
      ∃ g : towerGaloisGroup₂ k L A l S, ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1

def TowerRelativeTransitive : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' →
    ∀ W W' : towerPlace k L A l S',
      (∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) → (y' ∈ W.1 ↔ y' ∈ W'.1)) →
      ∃ g : towerGaloisGroup₂ k L A l S',
        (∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) → g y' = y') ∧
        ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1

def InertiaRestrictionSurjective : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' →
    ∀ (W : towerPlace k L A l S) (W' : towerPlace k L A l S'),
      (∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) → (y' ∈ W'.1 ↔ y ∈ W.1)) →
      ∀ g ∈ twStab W, ∃ g' ∈ twStab W', ∀ (y : twT k L A l S) (y' : twT k L A l S'),
        (y' : A) = (y : A) → ((g' y' : twT k L A l S') : A) = ((g y : twT k L A l S) : A)

def StabilizerEqInertia : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ W : towerPlace k L A l S, ((twStab W : Subgroup _) : Set (towerGaloisGroup₂ k L A l S)) = galoisInertiaSet L _ W.1

def TowerAutomorphismExtends₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S S' : Set (HPlace k L)), twBase k L A l → S ⊆ S' →
    ∀ ph : twT k L A l S ≃+* twT k L A l S,
      (∀ y : L, ∃ y' : L, ph (algebraMap L _ y) = algebraMap L _ y') →
      (∀ y : L, ∃ y' : L, ph.symm (algebraMap L _ y) = algebraMap L _ y') →
      (∀ c : k, ∃ c' : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c')) →
      (∀ c : k, ∃ c' : k,
        ph.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c')) →
      (∀ W : ValuationSubring (twT k L A l S), twOverSet k L S' _ W →
        twOverSet k L S' _ (W.comap ph.toRingHom)) →
      (∀ W : ValuationSubring (twT k L A l S), twOverSet k L S' _ W →
        twOverSet k L S' _ (W.comap ph.symm.toRingHom)) →
      ∃ ph' : twT k L A l S' ≃+* twT k L A l S',
        ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
          ((ph' y' : twT k L A l S') : A) = ((ph y : twT k L A l S) : A)

def CanonicalGeneratorExistsUnique : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l → ∀ z : ℕ → k, twRoots k l z →
    ∀ W : towerPlace k L A l S, (∃! si, twCan z W si) ∧
      ∀ si, twCan z W si → twStab W = (Subgroup.zpowers si).topologicalClosure

end G
end PadicSections

end
