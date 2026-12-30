import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace TameCoverOfLine

open KummerReductionSourceData HE

def RootsMemTameExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F), c ≠ 0 → c ≠ 1 →
    ∀ (N : ℕ), 1 ≤ N → ¬ p ∣ N → ∀ (w : Fin 3) (y : Cl (RatFunc F)), y ^ N = fF c w →
      y ∈ MaximalSolvablePrimeToPExtension₂ p c

end TameCoverOfLine
end G
end PadicSections
