import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.FiniteFieldClosureStatement

namespace PadicSections
namespace G
open B

def AFixFin {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) : Prop :=
  Set.Finite {c : Pic k F | (∃ D ∈ DegreeZeroDivisors k F, (QuotientAddGroup.mk D : Pic k F) = c) ∧
    Pic.push s c = c}

structure AFrobHyp {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (l : ℕ) (R : ℕ → F → F' → Prop) : Prop where
  rel : ∀ j, KummerRelation (l ^ j) (R j)
  down : ∀ j f f', R (j + 1) f f' → R j f f'
  frob : ∀ c' : HPlace k' F', ∃ (ps : ConstantPreservingAut₃ k F) (ps' : ConstantPreservingAut₃ k' F'),
    (∀ j f f', R j f f' → R j (ps.σ f) (ps'.σ f')) ∧ HPlace.push ps' c' = c' ∧ AFixFin ps

def DivisorDivisibilityTransfer : Prop :=
  ∀ (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'] (l : ℕ) [Fact l.Prime], PadicSections.V.IsAlgebraicOverFiniteField k →
    PadicSections.V.IsAlgebraicOverFiniteField k' → (l : k) ≠ 0 → (l : k') ≠ 0 → IsFunField k F → IsFunField k' F' →
    ∀ R : ℕ → F → F' → Prop, AFrobHyp (k := k) (k' := k') l R →
      ∀ (f : F) (f' : F'), R 1 f f' → f ∈ AUl k F l → f' ∈ AUl k' F' l

end G
end PadicSections
