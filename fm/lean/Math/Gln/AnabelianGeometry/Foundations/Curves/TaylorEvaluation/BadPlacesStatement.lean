import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open PadicSections.B

def LinearCombinationValueOrder : Prop :=
  ∀ (k F K₁ : Type) [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁],
    IsAlgClosed k → IsFunField k F → IsFunField k K₁ →
    ∀ (m : ℕ) (ph : Fin m → F) (c : Fin m → K₁), LinearIndependent k ph → c ≠ 0 →
      ∀ P : HPlace k K₁, ∃ r₀ : Fin m, c r₀ ≠ 0 ∧ ∃ S : Finset (HPlace k F),
        ∀ w : HPlace k F, w ∉ S → ∀ b : Fin m → k,
          (∀ r, w.1.valuation (ph r - algebraMap k F (b r)) < 1) →
            P.1.valuation (∑ r, c r * algebraMap k K₁ (b r)) = P.1.valuation (c r₀)

end G
end PadicSections
