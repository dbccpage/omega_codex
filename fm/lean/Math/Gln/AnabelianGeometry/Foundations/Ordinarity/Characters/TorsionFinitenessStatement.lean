import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

namespace PadicSections
namespace O
open PadicSections.B

def PicZeroPrimeToCharTorsionFinite : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → {x : PicardZero k F | N • x = 0}.Finite

end O
end PadicSections
