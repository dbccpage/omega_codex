import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open B

def HurwitzGenusInequality : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
    [IsScalarTower k F E], IsFunField k F → IsFunField k E → FiniteDimensional F E →
    Algebra.IsSeparable F E → ∀ gF gE : ℤ, IsGenus k F gF → IsGenus k E gE →
      (Module.finrank F E : ℤ) * (gF - 1) ≤ gE - 1

end G
end PadicSections
