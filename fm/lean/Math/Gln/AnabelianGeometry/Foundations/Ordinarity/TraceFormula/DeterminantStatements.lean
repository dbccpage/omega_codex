import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.OperatorStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

def PlaceValueNeZeroOffDivisor (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → 2 ≤ g → g < (q : ℤ) → ∀ m : FrobeniusModel q k F,
    CartierFacts.{u} q → PrincipalDivisorDegreeZero₅.{u} q → ∀ (a : F) (B : HDiv k F) (V : HPlace k F), a ≠ 0 → IsDivOf k F a B → B V = 0 → PlaceValue₂ V a ≠ 0

def DeterminantFromNewtonIdentities (q : ℕ) : Prop :=
  CartierFacts.{u} q → RiemannRochForForms.{u} q → FrobeniusPowFixedPlacesFinite.{u} q → PlacesDegreeOne.{u} q → UnitFunctionIsConstant.{u} q → PrincipalDivisorDegreeZero₅.{u} q →
    NewtonIdentitiesDet.{u} → EulerProductRecursion.{u} → PowFixedPointTraceFormula.{u} q → FormSectionsDimNonprincipal.{u} q → CharCoefEqDivisorSum.{u} q → DivisorEvalMul.{u} q → PlaceValueNeZeroOffDivisor.{u} q →
    DetEqCharCoef.{u} q

end O
end PadicSections
