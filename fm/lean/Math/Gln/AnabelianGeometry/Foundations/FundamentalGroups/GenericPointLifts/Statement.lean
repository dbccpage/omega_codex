import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.TameResidueStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def TowerAutomorphismExtension : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S),
      (∀ a : L, ∃ a' : L, si (algebraMap L A a) = algebraMap L A a' ∧
        h (algebraMap L _ a) = algebraMap L _ a') →
      (∀ a : L, ∃ a' : L, si.symm (algebraMap L A a) = algebraMap L A a' ∧
        h.symm (algebraMap L _ a) = algebraMap L _ a') →
      (∀ c : k, ∃ c' : k, si (algebraMap k A c) = algebraMap k A c') →
      (∀ c : k, ∃ c' : k, si.symm (algebraMap k A c) = algebraMap k A c') →
      (∀ V ∈ S, ∀ V' : HPlace k L, (∀ a a' : L, si (algebraMap L A a) = algebraMap L A a' →
        (a ∈ V.1 ↔ a' ∈ V'.1)) → V' ∈ S) →
      (∃ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
        (∀ y, τ (io y) = io (h y)) ∧ ∀ b : A, τ (algebraMap F _ (algebraMap A F b)) =
          algebraMap F _ (algebraMap A F (si b))) ∧
      ((∀ y : twT k L A l S, ((h y : twT k L A l S) : A) = si (y : A)) →
        ∀ Wη : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S),
          (∀ y : twT k L A l S,
            Wη.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1) →
          ∃ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
            (∀ y, τ (io y) = io (h y)) ∧ (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) =
              algebraMap F _ (algebraMap A F (si b))) ∧ ∀ m, τ m ∈ Wη.1 ↔ m ∈ Wη.1)


def ResidueAutomorphismInduced : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
      (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
      (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)
      (a : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ f : F, ∃ f' : F, a (algebraMap F _ f) = algebraMap F _ f') →
      (∀ m, a m ∈ R.B ↔ m ∈ R.B) →
      ∃ abar : twT k L A l (insert z S) ≃+* twT k L A l (insert z S),
        (∀ b : R.B, ∃ h : a b ∈ R.B, R.r ⟨a b, h⟩ = abar (R.r b)) ∧
        ∀ g g' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), twIsConj a g g' →
          twIsConj abar (R.red g) (R.red g')

def TrivialLiftActsInner : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ S : Set (HPlace k L), twHypS S →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃ₐ[L] A), (∀ y : twT k L A l S, si (y : A) = (y : A)) →
    ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ y, τ (io y) = io y) →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
      ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
        ∀ g g', twIsConj τ g g' → g' = j * g * j⁻¹

def IsTowerLift {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) (si : A ≃ₐ[L] A) (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)) : Prop :=
  (∀ y y' : twT k L A l S, (y' : A) = si (y : A) → τ (io y) = io y') ∧
    ∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))

def LiftActionContinuous : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)), U.Normal →
      IsOpen (U : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) →
      ∃ V : Subgroup (A ≃ₐ[L] A), IsOpen (V : Set (A ≃ₐ[L] A)) ∧ ∀ si ∈ V,
        ∃ τ, IsTowerLift io si τ ∧ ∀ g g', twIsConj τ g g' → g' * g⁻¹ ∈ U

def GaussRingPreserved : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
      (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
      O.comap (algebraMap L A) = z.1 →
    ∀ (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io)
      (si : A ≃+* A) (ta : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)), (∀ b : A, si b ∈ O ↔ b ∈ O) →
      (∀ b : A, ta (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
      (∀ a : L, ∃ a' : L, ta (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a')) →
      (∀ a : L, ∃ a' : L,
        ta.symm (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a')) →
      ∀ m, ta m ∈ R.B ↔ m ∈ R.B

def TowerPlacesOverPoints : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    (∀ xi : twT k L A l S →+* A, (∀ c : k, xi (algebraMap L _ (algebraMap k L c)) =
        algebraMap k A c) →
      (∃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), ∀ y,
        W.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1) ∧
      ∀ W W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S),
        (∀ y, W.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1) →
        (∀ y, W'.1.valuation (io y - algebraMap F _ (algebraMap A F (xi y))) < 1) →
        ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
          ∀ m, j m ∈ W'.1 ↔ m ∈ W.1) ∧
    ∀ V : towerPlace k L A l S,
      (∃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), W.1.comap io = V.1) ∧
      ∀ W W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), W.1.comap io = V.1 → W'.1.comap io = V.1 →
        ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
          ∀ m, j m ∈ W'.1 ↔ m ∈ W.1

def BaseChangeFunctionFieldExists : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A], IsAlgClosed k → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A →
    ∃ (F : Type) (_ : Field F) (_ : Algebra A F) (_ : Algebra L F), IsBaseChangeFunctionField k L A F

def PointPushingImplication : Prop :=
  BaseChangeFunctionFieldExists → ConstantReductionRankOne → TowerAutomorphismExtension → ResidueAutomorphismInduced → TrivialLiftActsInner → LiftActionContinuous →
    GaussRingPreserved → TowerPlacesOverPoints → TowerReductionExists → TowerEmbeddingExists → RankOneOverPlace → frobeniusPush

def PushAndSectionImplication : Prop :=
  BaseChangeFunctionFieldExists → ConstantReductionRankOne → TowerAutomorphismExtension → ResidueAutomorphismInduced → TrivialLiftActsInner → LiftActionContinuous →
    GaussRingPreserved → TowerPlacesOverPoints → TowerReductionExists → TowerEmbeddingExists → RankOneOverPlace → pushOnDatumQuotientAllTowers

end G
end PadicSections
