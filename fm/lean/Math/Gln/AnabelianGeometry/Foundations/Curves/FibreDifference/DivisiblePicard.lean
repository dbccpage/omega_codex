import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def PicHyp (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  (∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x) ∧
    (∀ N : ℕ, 1 ≤ N → Finite (Pic0Tors k F N))

theorem PicHyp.div {k F : Type} [Field k] [Field F] [Algebra k F] (h : PicHyp k F) (N : ℕ)
    (hN : 1 ≤ N) (x : PicardZero k F) : ∃ y : PicardZero k F, N • y = x := h.1 N hN x

theorem PicHyp.fin {k F : Type} [Field k] [Field F] [Algebra k F] (h : PicHyp k F) (N : ℕ)
    (hN : 1 ≤ N) : Finite (Pic0Tors k F N) := h.2 N hN

end G
end PadicSections

end
