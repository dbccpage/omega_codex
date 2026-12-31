import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MasonInequality.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B

def UnitEquationFiniteness : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    p.Prime → IsFunField k F → ∀ S : Finset (HPlace k F),
    {z : F | IsSUnitAtPlaces S z ∧ IsSUnitAtPlaces S (1 - z) ∧ ¬ IsPthPower p z}.Finite

def UnitEquationFinitenessOfMason : Prop := MasonInequality → UnitEquationFiniteness

end GenusZeroPrimeToP
end G
end PadicSections
