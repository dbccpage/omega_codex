import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

def InfinitelyManyPlaces₂ : Prop :=
  ∀ (ka Dd : Type) [Field ka] [Finite ka] [Field Dd] [Algebra ka Dd], B.IsFunField ka Dd →
    {s : ValuationSubring Dd | s ≠ ⊤}.Infinite

def AlgebraicValuationRankOne : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ PP : ValuationSubring (AlgebraicClosure ℚ),
    PP.valuation (p : AlgebraicClosure ℚ) < 1 →
    ∀ d a : AlgebraicClosure ℚ, d ≠ 0 → (∀ j : ℕ, d * a ^ j ∈ PP) → a ∈ PP

end G
end PadicSections
