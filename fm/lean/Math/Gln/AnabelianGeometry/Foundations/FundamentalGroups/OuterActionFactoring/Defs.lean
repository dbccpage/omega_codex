import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def GaloisGroupProLFinitelyGenerated : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ S : Set (HPlace k L), twHypS S →
      CgProL l (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)) ∧
      ∃ (d : ℕ) (x : Fin d → towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)),
        Dense ((Subgroup.closure (Set.range x) : Subgroup _) : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))

def LiftConjugationFrattiniQuotient : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → PadicSections.V.IsAlgebraicOverFiniteField k → ∀ S : Set (HPlace k L), twHypS S →
    ∀ io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ (si : A ≃ₐ[L] A) (τ : RingAut (twT A F AA l (ConstantAndGenericPlaces k L A F S))), IsTowerLift io si τ →
    ∀ χ : CgChar l (⊤ : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))),
    ∀ g g' : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), twIsConj (τ ^ l) g g' →
      χ.1 ⟨g', Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩

def TowerGaloisProperty : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A], IsAlgClosed k → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A → ∀ (l : ℕ), l.Prime → (l : k) ≠ 0 → ∀ S : Set (HPlace k L), S.Finite →
    ∀ N : Subgroup (A ≃ₐ[L] A), N.Normal → IsOpen (N : Set (A ≃ₐ[L] A)) →
      (∀ si : A ≃ₐ[L] A, ∃ a : ℕ, si ^ (l ^ a) ∈ N) →
      (∀ z : HPlace k L, z ∉ S → ∀ O : ValuationSubring A, O.comap (algebraMap L A) = z.1 →
        ∀ si : A ≃ₐ[L] A, (∀ b : A, si b ∈ O ↔ b ∈ O) → si ∈ N) →
      ∀ si : A ≃ₐ[L] A, (∀ y : twT k L A l S, si (y : A) = (y : A)) → si ∈ N

def FinitelyGeneratedProfiniteOpenBasis : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (d : ℕ) (x : Fin d → G),
    Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) →
    ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) →
      ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ U ≤ V ∧
        ∀ σ : G ≃* G, Continuous σ → ∀ g ∈ U, σ g ∈ U

end G
end PadicSections
