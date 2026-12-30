import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.OneLevelStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace G
open B

def DivisorModIsoOverFiniteFieldClosure : Prop :=
  ∀ (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'] (l : ℕ) [Fact l.Prime], PadicSections.V.IsAlgebraicOverFiniteField k →
    PadicSections.V.IsAlgebraicOverFiniteField k' → (l : k) ≠ 0 → (l : k') ≠ 0 → IsFunField k F → IsFunField k' F' →
    ∀ R : F → F' → Prop, KummerRelation l R → ConditionAtPrimeL (k := k) (k' := k') l R →
      DegreeZeroDivisorModIso (k := k) (k' := k') l R

end G
end PadicSections
