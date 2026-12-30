import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroUniqueness

def CuspStabilizersDistinct : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (l n : ℕ), l.Prime → (l : k) ≠ 0 → 3 ≤ n →
    ∀ a : Fin n → Option k, Function.Injective a →
    ∀ W W' : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (HR.ptS a),
      twOverSet k (RatFunc k) (HR.ptS a) _ W.1 → twOverSet k (RatFunc k) (HR.ptS a) _ W'.1 →
      W ≠ W' → twStab W ≠ twStab W'

end GenusZeroUniqueness
end G
end PadicSections
