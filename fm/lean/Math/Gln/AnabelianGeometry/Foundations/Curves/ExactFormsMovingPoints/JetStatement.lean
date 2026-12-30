import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def ExistsHasseDerivativeJets (p : ℕ) : Prop :=
  IsAlgClosed k → CharP k p → p.Prime → IsFunField k F →
  ∀ t : F, dd (k := k) t ≠ 0 → ∀ r : ℕ, ∃ J : Fin r → (F →ₗ[k] F),
    ∀ (w : HPlace k F) (c : k), IsUnif w (t - algebraMap k F c) → ∀ g : F, g ∈ w.1 →
      (∀ i, J i g ∈ w.1) ∧ ∃ a : Fin r → k,
        (∀ i, w.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
        w.1.valuation (g - ∑ i, algebraMap k F (a i) * (t - algebraMap k F c) ^ (i : ℕ)) ≤
          w.1.valuation (t - algebraMap k F c) ^ r

end G
end PadicSections

end
