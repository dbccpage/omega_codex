import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section

namespace PadicSections
namespace G

def FrobeniusOfMultipleDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : HE.RatFuncZModClosure p), c ∈ HE.kSet (K := RatFunc (ZMod p)) p →
    ∀ n : ℕ, 1 ≤ n → c ^ (p ^ n) = c →
    ∃ W : ValuationSubring (HE.RatFuncZModClosure p), W.valuation (HE.cX p - c) < 1 ∧
      ∃ x : HE.RatFuncZModGaloisGroup p, HE.Fr p x W n

end G
end PadicSections

end
