import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace O
open PadicSections.B

def DifferentialSpaceDimOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → RiemannRochForForms.{u} q → PrincipalDivisorDegreeZero₅.{u} q → ∀ D : HDiv k F, D.deg = 0 → D ∉ Prin k F →
      FiniteDimensional k (BoundedPoleForms k F D) ∧ (Module.finrank k (BoundedPoleForms k F D) : ℤ) = g - 1

def SimplePoleSectionsSumOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → RiemannRochForForms.{u} q → PlacesDegreeOne.{u} q → PrincipalDivisorDegreeZero₅.{u} q → ∀ (S : Finset (HPlace k F)) (D : HDiv k F), D.deg = 0 → D ∉ Prin k F → (∀ V ∈ S, D V = 0) →
      (∀ x ∈ S, Module.finrank k (BoundedPoleForms k F (D + Finsupp.single x 1)) = Module.finrank k (BoundedPoleForms k F D) + 1) ∧
      Module.finrank k (BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S)) = Module.finrank k (BoundedPoleForms k F D) + S.card ∧
      BoundedPoleForms k F (D + ReducedDivisorOfFinset₃ S) = BoundedPoleForms k F D ⊔ ⨆ x ∈ S, BoundedPoleForms k F (D + Finsupp.single x 1)

def CharSumEqDivisorValueSumOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → PlacesDegreeOne.{u} q → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      m.cCoef g (m.ch (-(HDiv.push m.pi.inv M))) =
        ∑ᶠ E ∈ {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1}, DivisorValue a E

def FrobeniusDatumExistsOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → MovingLemma.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → ∀ M : HDiv k F, m.InKer M → ∃ (D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a

def CharSumFrobeniusInvPowOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → MovingLemma.{u} q → ∀ X : HDiv k F, m.InKer X →
      m.cCoef g (m.ch (HDiv.push m.pi.inv X)) ^ m.Q = m.cCoef g (m.ch X)

def FrobeniusDifferencesUnitIdealOfHasDiv (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PadicSections.Z.ExistsPrincipalDivisor.{u} q → PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q → ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
      ∃ (n : ℕ) (b c : Fin n → F), (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (b j)) ∧ (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (c j)) ∧
        ∑ j, b j * (m.InverseAutPow (c j) - c j) = 1

end O
end PadicSections
