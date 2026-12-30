import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

def InvariantEffectiveDivisorsAsLines : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [Field F]
  [Algebra k F], p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F →
    ∀ m : PadicSections.O.FrobeniusModel p k F, ∀ r : ℕ, 1 ≤ r → ∀ D : HDiv k F, Inv (PlacePermOfAut m.pi ^ r) D →
      FiniteDimensional k (LSp D) →
      ({E : HDiv k F | 0 ≤ E ∧ Inv (PlacePermOfAut m.pi ^ r) E ∧ E - D ∈ Prin k F}.ncard : ℤ) *
          (((p ^ m.s : ℕ) : ℤ) ^ r - 1) =
        ((p ^ m.s : ℕ) : ℤ) ^ (r * Module.finrank k (LSp D)) - 1

end K
end PadicSections
