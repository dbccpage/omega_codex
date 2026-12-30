import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def WeilCharacterSumBound : Prop :=
  ∀ (F' K' : Type) [Field F'] [Fintype F'] [Field K'] [Algebra F' K'] (g₀ : ℤ)
    (Si : Finset (B.HPlace F' K')) (Xs : Finset (B.HPlace F' K')) (y : K')
    (yv : B.HPlace F' K' → F'ˣ) (ch : F'ˣ →* ℂˣ),
    B.IsFunField F' K' → B.IsGenus F' K' g₀ → y ≠ 0 →
    (∀ V : B.HPlace F' K', V ∉ Si → V.1.valuation y = 1) →
    (∀ V : B.HPlace F' K', V ∈ Xs ↔ V.deg = 1 ∧ V ∉ Si) →
    (∀ V ∈ Xs, V.1.valuation (y - algebraMap F' K' (yv V : F')) < 1) →
    (∀ V ∈ Xs, ∀ W ∈ Xs, ch (yv V) = ch (yv W)) ∨
      ‖∑ V ∈ Xs, ((ch (yv V) : ℂˣ) : ℂ)‖ ≤
        (2 * (g₀ : ℝ) + 2 * ∑ V ∈ Si, (V.deg : ℝ)) * Real.sqrt (Fintype.card F')

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
