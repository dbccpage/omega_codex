import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GaloisConjHomeomorphism : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [Algebra K M] (τ : M ≃+* M),
    (∀ a : K, ∃ a' : K, τ (algebraMap K M a) = algebraMap K M a') →
    (∀ a : K, ∃ a' : K, τ.symm (algebraMap K M a) = algebraMap K M a') →
    ∃ c : (M ≃ₐ[K] M) ≃ₜ* (M ≃ₐ[K] M), ∀ σ x, c σ x = τ (σ (τ.symm x))

def AutExtendsToAlgClosure : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A], IsAlgClosed A → Algebra.IsAlgebraic K A →
    ∀ ψ : K ≃+* K, ∃ si : A ≃+* A, ∀ y : K, si (algebraMap K A y) = algebraMap K A (ψ y)

def InvariantValuationExtension : Prop :=
  ∀ (K A : Type) [Field K] [Field A] [Algebra K A], IsAlgClosed A → Algebra.IsAlgebraic K A →
    ∀ (V : ValuationSubring K) (ψ : K ≃+* K), (∀ a, ψ a ∈ V ↔ a ∈ V) →
    ∃ O : ValuationSubring A, O.comap (algebraMap K A) = V ∧
      ∃ si : A ≃+* A, (∀ y : K, si (algebraMap K A y) = algebraMap K A (ψ y)) ∧
        ∀ b, si b ∈ O ↔ b ∈ O

def TowerPlacesConjugateOver : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsAlgClosed k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (K : IntermediateField L A), K ≤ twT k L A l S →
    ∀ W₁ W₂ : towerPlace k L A l S,
      (∀ y : twT k L A l S, (y : A) ∈ K → (y ∈ W₁.1 ↔ y ∈ W₂.1)) →
      ∃ j : towerGaloisGroup₂ k L A l S, (∀ y : twT k L A l S, (y : A) ∈ K → j y = y) ∧
        ∀ m, j m ∈ W₂.1 ↔ m ∈ W₁.1

def FrobeniusPreservesTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (x : HPlace k L), twTowHyp k L A l S → x ∉ S →
    ∀ (W : towerPlace k L A l (insert x S)), W.1.comap (algebraMap L _) = x.1 →
    ∀ (Q : ℕ) (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)), twFrob Q php →
      W.1.comap php.toRingHom = W.1 →
      (∀ y : twT k L A l (insert x S), (y : A) ∈ twT k L A l S →
        ((php y : twT k L A l (insert x S)) : A) ∈ twT k L A l S ∧
        ((php.symm y : twT k L A l (insert x S)) : A) ∈ twT k L A l S) ∧
      ∀ V ∈ S, ∀ V' : HPlace k L,
        ((∀ a a' : L, php (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ V'.1)) ∨
         (∀ a a' : L, php.symm (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ V'.1))) →
        V' ∈ S

def GaloisPreservesTowerImage : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) (y : twT k L A l S), ∃ y', σ (io y) = io y'

def LiftPreservesFunctionField : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S)
      (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, ∃ a' : L, h (algebraMap L _ a) = algebraMap L _ a') →
      (∀ a : L, ∃ a' : L, h.symm (algebraMap L _ a) = algebraMap L _ a') →
      (∀ y, τ (io y) = io (h y)) →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
      (∀ f : F, ∃ f' : F, τ (algebraMap F _ f) = algebraMap F _ f') ∧
        ∀ f : F, ∃ f' : F, τ.symm (algebraMap F _ f) = algebraMap F _ f'

def FrobeniusActionOnInertia : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (q : ℕ), (∃ d : ℕ, q = ringChar k ^ d) →
    ∀ (si : A ≃+* A), (∀ c : k, si (algebraMap k A c) = algebraMap k A c ^ q) →
    ∀ τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ f : F, ∃ f' : F, τ (algebraMap F _ f) = algebraMap F _ f') →
      (∀ f : F, ∃ f' : F, τ.symm (algebraMap F _ f) = algebraMap F _ f') →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
    ∀ Wη : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ y : twT k L A l S,
        Wη.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1) →
      (∀ m, τ m ∈ Wη.1 ↔ m ∈ Wη.1) →
      ∀ σ σ' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), σ ∈ twStab Wη → twIsConj τ σ σ' → σ' = σ ^ q

def LiftMovesCusps : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃+* A) (h : twT k L A l S ≃+* twT k L A l S)
      (τ : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, ∃ a' : L, h (algebraMap L _ a) = algebraMap L _ a') →
      (∀ a : L, ∃ a' : L, h.symm (algebraMap L _ a) = algebraMap L _ a') →
      (∀ V ∈ S, ∀ V' : HPlace k L,
        (∀ a a' : L, h (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ V'.1)) → V' ∈ S) →
      (∀ y, τ (io y) = io (h y)) →
      (∀ b : A, τ (algebraMap F _ (algebraMap A F b)) = algebraMap F _ (algebraMap A F (si b))) →
    ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantPlacesOver k L A F S) _ W.1 →
      ∃ W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantPlacesOver k L A F S) _ W'.1 ∧
        ∀ σ σ', twIsConj τ σ σ' → (σ ∈ twStab W ↔ σ' ∈ twStab W')

def CuspInertiaReduction : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L),
      (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
      (∀ (P : HPlace A F) (Q : HPlace (IsLocalRing.ResidueField O) L),
        P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q) →
      O.comap (algebraMap L A) = z.1 →
    ∀ (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (R : TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io) (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)),
      twOverSet A F (ConstantPlacesOver k L A F S) _ W.1 →
      ∃ W' : towerPlace k L A l (insert z S), twOverSet k L S _ W'.1 ∧
        (twStab W).map R.red.toMulEquiv.toMonoidHom = twStab W'

def RestrictionOpenSubgroup : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), IsAlgClosed A → Algebra.IsAlgebraic L A →
    ∀ V : Subgroup (A ≃ₐ[L] A), IsOpen (V : Set (A ≃ₐ[L] A)) →
      ∃ U : Set (towerGaloisGroup₂ k L A l S), IsOpen U ∧ (1 : towerGaloisGroup₂ k L A l S) ∈ U ∧
        ∀ g ∈ U, ∃ si ∈ V, ∀ y : twT k L A l S, si (y : A) = (g y : A)

end G
end PadicSections
