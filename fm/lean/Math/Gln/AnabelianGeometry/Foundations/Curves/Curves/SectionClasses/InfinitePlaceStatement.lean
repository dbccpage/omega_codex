import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def SmoothPointAtInfinityHasPlace : Prop := ∀ (Om F : Type u) [Field Om] [Field F] [Algebra Om F] (f : Om[X])
  (g : ℕ) (C : KCurve Om F f), KSmooth f g → ∀ w : Om, w ^ 2 = f.coeff (2 * g + 2) →
  ∃ V, C.IsSecondChartPoint g V 0 w

end K
end PadicSections

end
