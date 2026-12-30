import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.DeterminantStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def IteratedValueEqOrbitSumValue (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) →
      ∀ (i : ℕ) (x : HPlace k F), 0 < i → (HPlace.push m.pi)^[i] x = x → (∀ j < i, D ((HPlace.push m.pi)^[j] x) = 0) →
      PlaceValue₂ x (m.powFn a i) = DivisorValue a (PlaceOrbitSum m.pi i x)

def CharSumEqDivisorValueSum (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → PlacesDegreeOne.{u} q → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      m.cCoef g (m.ch (-(HDiv.push m.pi.inv M))) =
        ∑ᶠ E ∈ {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1}, DivisorValue a E

def FrobeniusDatumExistsOfPrincipalDegree (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → MovingLemma.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → ∀ M : HDiv k F, m.InKer M → ∃ (D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a

def CharSumFrobeniusInvPow (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → UnitFunctionIsConstant.{u} q → MovingLemma.{u} q → ∀ X : HDiv k F, m.InKer X →
      m.cCoef g (m.ch (HDiv.push m.pi.inv X)) ^ m.Q = m.cCoef g (m.ch X)

def FrobeniusDifferencesUnitIdeal (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    PrincipalDivisorDegreeZero₅.{u} q → CartierFacts.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q → ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
      ∃ (n : ℕ) (b c : Fin n → F), (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (b j)) ∧ (∀ j, IsRegularOffDivisor (ReducedDivisorOfFinset₃ S) (c j)) ∧
        ∑ j, b j * (m.InverseAutPow (c j) - c j) = 1

def TraceFormulaFirstPowerOfStages (q : ℕ) : Prop :=
  CartierFacts.{u} q → RiemannRochForForms.{u} q → PlacesDegreeOne.{u} q → PrincipalDivisorDegreeZero₅.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q →
    FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → TwistedTraceStableOfHyp.{u} q → TwistedTraceInvariantOfHyp.{u} q → TwistedTraceLinearOfHyp.{u} q →
    FrobeniusDifferencesUnitIdeal.{u} q → TwistedCartierResidue.{u} q → SimplePoleSectionsSum.{u} q → TraceOfLineQuotient.{u} → FixedPointTraceFormula.{u} q

def TraceFormulaPowersOfStages (q : ℕ) : Prop :=
  CartierFacts.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → PrincipalDivisorDegreeZero₅.{u} q → AutActsOnForms.{u} q → AutCommutesCartier.{u} q → FixedPointTraceFormula.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q →
    FormActionPow.{u} q → PlaceActionPow.{u} q → TwistedCartierPowOfComm.{u} q → PowFunctionDivisor.{u} q → IteratedValueEqOrbitSumValue.{u} q → PowFixedPointTraceFormula.{u} q

def DeterminantEqCharSumOfStages (q : ℕ) : Prop :=
  CartierFacts.{u} q → RiemannRochForForms.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → PlacesDegreeOne.{u} q → UnitFunctionIsConstant.{u} q → PrincipalDivisorDegreeZero₅.{u} q →
    NewtonIdentitiesDet.{u} → EulerProductRecursion.{u} → PowFixedPointTraceFormula.{u} q → FormSectionsDimNonprincipal.{u} q → CharSumEqDivisorValueSum.{u} q → DivisorEvalMul.{u} q → PlaceValueNeZeroOffDivisor.{u} q →
    DetEqCharCoef.{u} q

end O
end PadicSections
