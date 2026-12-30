import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.AlgebraicClosureStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

namespace PadicSections
namespace H

open PadicSections.B

def KummerCoverUnramifiedAlgClosed : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F]
    [Algebra F F'] [Algebra k F'] [IsScalarTower k F F'], IsFunField k F → IsFunField k F' →
    ∀ (n : ℕ) (f : F) (y : F'), 0 < n → (n : k) ≠ 0 → y ^ n = algebraMap F F' f →
      IntermediateField.adjoin F {y} = ⊤ → Module.finrank F F' = n → OrderDivisibleEverywhere (K := k) n f →
      ∀ P' : HPlace k F', ∃ P : HPlace k F, PadicSections.V.LiesOverWithRamificationIndex P' P 1

end H
end PadicSections
