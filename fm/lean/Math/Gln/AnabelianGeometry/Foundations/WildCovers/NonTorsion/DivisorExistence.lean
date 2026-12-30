import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace Y

open B

def PrincipalDivisorExists : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], IsAlgClosed k → CharZero k →
    IsFunField k F → ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D ∧ ∀ V ∈ D.support, V.deg = 1

end Y
end PadicSections
