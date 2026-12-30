import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open Polynomial

def BoundedBivariateRelation : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (x y : F), Transcendental K x →
    FiniteDimensional (IntermediateField.adjoin K {x}) F →
    ∃ p : K[X][X], p ≠ 0 ∧ aevalAeval (R := K) x y p = 0 ∧
      p.natDegree ≤ Module.finrank (IntermediateField.adjoin K {x}) F ∧
      ∀ q : K[X][X], aevalAeval (R := K) x y q = 0 → p ∣ q

end UltralimitFunctionField
end G
end PadicSections
