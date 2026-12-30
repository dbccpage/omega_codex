import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

def ExistsReducedDivisorThroughPlace : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    (∀ (x : HPlace k F) (Z : HDiv k F), ∃ (h : F) (R : HDiv k F), h ≠ 0 ∧ IsDivOf k F h R ∧
      IsReducedDivisor₂ R ∧ R x ≠ 0 ∧ ∀ V, V ≠ x → Z V ≠ 0 → R V = 0) ∧
    (∀ D Z : HDiv k F, D.deg = 0 → ∃ R : HDiv k F, IsReducedDivisor₂ R ∧ R ≠ 0 ∧
      (∀ V, Z V ≠ 0 → R V = 0) ∧ R - D ∈ Prin k F)

end G
end PadicSections
