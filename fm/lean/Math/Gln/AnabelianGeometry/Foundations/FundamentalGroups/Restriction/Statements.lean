import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace TowerRestriction

open B FrattiniFrame

def TowerRestrictionHypotheses (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ l.Prime ∧ (l : k) ≠ 0

def TowerMonotone : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ → twT k L A l S₀ ≤ twT k L A l S₁

def RestrictionExistsSurjective : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ →
    ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) ∧ Continuous f ∧
      Function.Surjective f

def RestrictionKernelDescription : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)) (x : HPlace k L), TowerRestrictionHypotheses k L A l → S₀.Finite → x ∉ S₀ →
    S₁ = insert x S₀ →
    ∀ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) →
    f.ker = (Subgroup.normalClosure (⋃ (W : towerPlace k L A l S₁)
      (_ : W.1.comap (algebraMap L _) = x.1), (twStab W : Set (towerGaloisGroup₂ k L A l S₁)))).topologicalClosure

def Above (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    {S₀ S₁ : Set (HPlace k L)} (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀) : Prop :=
  ∀ (y : twT k L A l S₀) (y' : twT k L A l S₁), (y' : A) = (y : A) → (y' ∈ W₁.1 ↔ y ∈ W₀.1)

def RestrictionMapsStabilizers : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ →
    ∀ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) →
    (∀ W₀ : towerPlace k L A l S₀, ∃ W₁ : towerPlace k L A l S₁, Above k L A l W₁ W₀) ∧
    (∀ W₁ : towerPlace k L A l S₁, ∃ W₀ : towerPlace k L A l S₀, Above k L A l W₁ W₀) ∧
    ∀ (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀), Above k L A l W₁ W₀ →
      (twStab W₁).map f = twStab W₀

def FrattiniSeriesImage : Prop :=
  ∀ (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G'] (f : G →* G'),
    Continuous f → Function.Surjective f → ∀ l j, (frattiniSeries₂ G l j).map f = frattiniSeries₂ G' l j


def CanonicalGeneratorsLift : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l b : ℕ)
    (S₀ S₁ : Set (HPlace k L)) (x : HPlace k L) (ze : k), TowerRestrictionHypotheses k L A l → S₀.Finite → x ∉ S₀ →
    S₁ = insert x S₀ → IsPrimitiveRoot ze (l ^ b) →
    ∀ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) →
    ∀ (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀), Above k L A l W₁ W₀ →
      (∀ si, IsCanonicalGeneratorAtLevel l b ze W₁ si → IsCanonicalGeneratorAtLevel l b ze W₀ (f si)) ∧
      ∀ ta, IsCanonicalGeneratorAtLevel l b ze W₀ ta → ∃ si, IsCanonicalGeneratorAtLevel l b ze W₁ si ∧ f si = ta

def AuxiliaryRankStatement : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S₀ S₁ : Set (HPlace k L)), TowerRestrictionHypotheses k L A l → S₀ ⊆ S₁ →
    ∀ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, (∀ si, IsRes l si (f si)) →
    ∀ N : Subgroup (towerGaloisGroup₂ k L A l S₀),
      letI : Algebra k (IntermediateField.fixedField (N.comap f)) :=
        ((algebraMap L (IntermediateField.fixedField (N.comap f))).comp (algebraMap k L)).toAlgebra
      letI : Algebra k (IntermediateField.fixedField N) :=
        ((algebraMap L (IntermediateField.fixedField N)).comp (algebraMap k L)).toAlgebra
      Nat.card (Pic0Tors k (IntermediateField.fixedField (N.comap f)) (ringChar k)) =
        Nat.card (Pic0Tors k (IntermediateField.fixedField N) (ringChar k))

end TowerRestriction
end G
end PadicSections
