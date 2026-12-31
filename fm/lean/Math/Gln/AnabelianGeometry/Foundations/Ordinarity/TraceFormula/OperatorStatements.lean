import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def TwistedTraceStableOfHyp (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RiemannRochForForms.{u} q → FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → ∀ j : ℕ, n + 1 ≤ j →
      DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (((j + 1 : ℕ)) : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedTraceInvariantOfHyp (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RiemannRochForForms.{u} q → FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b c : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) c →
      ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b * m.InverseAutPow c) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b * c) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedTraceLinearOfHyp (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → RiemannRochForForms.{u} q → FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    ∀ (n : ℕ) (b b' : F), InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b → InL ((n : ℤ) • ReducedDivisorOfFinset₃ S) b' →
      ∀ j : ℕ, n + 1 ≤ j → DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((b + b') • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) + DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b' • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) ∧
        ∀ c : k, DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a ((algebraMap k F c * b) • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S) = c * DifferentialSpaceTrace (fun ω => TwistedCartierOperator C P m.s a (b • ω)) (D + (j : ℤ) • ReducedDivisorOfFinset₃ S)

def TwistedCartierPowOfComm (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → AutCommutesCartier.{u} q → ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (P₁ : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms m.pi.inv P₁ →
      ∀ (i : ℕ) (hi : 0 < i) (P' : KaehlerDifferential k F →+ KaehlerDifferential k F), IsAutActionOnForms (m.pow i hi).pi P' → (∀ ω, P' ω = (⇑P)^[i] ω) →
      ∀ (a : F) (ω : KaehlerDifferential k F), (TwistedCartierOperator C P m.s a)^[i] ω = TwistedCartierOperator C P' (m.pow i hi).s (m.powFn a i) ω

def FixedPointTraceFormula (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P →
    ∀ (S : Finset (HPlace k F)), (∀ V, V ∈ S ↔ HPlace.push m.pi V = V) →
    ∀ (D : HDiv k F) (a : F), a ≠ 0 → IsDivOf k F a (D - m.Q • HDiv.push m.pi.inv D) → (∀ V ∈ S, D V = 0) →
    D.deg = 0 → D ∉ Prin k F → DifferentialSpaceTrace (TwistedCartierOperator C P m.s a) D = - ∑ x ∈ S, PlaceValue₂ x a

def PowFixedPointTraceFormula (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      D.deg = 0 → D ∉ Prin k F → ∀ L : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D, (∀ ω, (L ω : KaehlerDifferential k F) = TwistedCartierOperator C P m.s a ω) →
      ∀ i : ℕ, 0 < i → (i : ℤ) < g →
        LinearMap.trace k (BoundedPoleForms k F D) (L ^ i) =
          - ∑ᶠ x ∈ {x : HPlace k F | (HPlace.push m.pi)^[i] x = x}, DivisorValue a (PlaceOrbitSum m.pi i x)

def DetEqCharCoef (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    ∀ (C P : KaehlerDifferential k F →+ KaehlerDifferential k F), IsCartier q C → IsAutActionOnForms m.pi P → ∀ (M D : HDiv k F) (a : F), m.IsTraceFormulaDatum g M D a →
      D.deg = 0 → D ∉ Prin k F → ∀ L : BoundedPoleForms k F D →ₗ[k] BoundedPoleForms k F D, (∀ ω, (L ω : KaehlerDifferential k F) = TwistedCartierOperator C P m.s a ω) →
      LinearMap.det (-L) = m.cCoef g (m.ch (-(HDiv.push m.pi.inv M)))

def FixedPointTraceFormulaImpl (q : ℕ) : Prop :=
  CartierFacts.{u} q → RiemannRochForForms.{u} q → PlacesDegreeOne.{u} q → PrincipalDivisorDegreeZero₅.{u} q → RegularFunctionsNullstellensatz.{u} q → RegularFunctionsSeparatePlaces₂.{u} q →
    FormSectionsMonoMul.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q → TwistedTraceStableOfHyp.{u} q → TwistedTraceInvariantOfHyp.{u} q → TwistedTraceLinearOfHyp.{u} q →
    FrobeniusDifferencesUnitIdeal₂.{u} q → TwistedCartierResidue.{u} q → SimplePoleSectionsSum.{u} q → TraceOfLineQuotient.{u} → FixedPointTraceFormula.{u} q

def PowFixedPointTraceFormulaImpl (q : ℕ) : Prop :=
  CartierFacts.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → AutActsOnForms.{u} q → AutCommutesCartier.{u} q → FixedPointTraceFormula.{u} q → TwistedCartierLinear.{u} q → TwistedCartierPoleBound.{u} q →
    FormActionPow.{u} q → PlaceActionPow.{u} q → TwistedCartierPowOfComm.{u} q → PowFunctionDivisor.{u} q → PowFunctionValue.{u} q → PowFixedPointTraceFormula.{u} q

def DetEqCharCoefOfNewton (q : ℕ) : Prop :=
  CartierFacts.{u} q → RiemannRochForForms.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → PlacesDegreeOne.{u} q → UnitFunctionIsConstant.{u} q → PrincipalDivisorDegreeZero₅.{u} q →
    NewtonIdentitiesDet.{u} → EulerProductRecursion.{u} → PowFixedPointTraceFormula.{u} q → FormSectionsDimNonprincipal.{u} q → CharCoefEqDivisorSum.{u} q → DivisorEvalMul.{u} q → ValueNeZeroOffDivisor.{u} q →
    DetEqCharCoef.{u} q

end O
end PadicSections
