import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

def SmoothAffinePointHasPlace : Prop := ∀ (Om F : Type u) [Field Om] [Field F] [Algebra Om F] (f : Om[X])
  (g : ℕ) (C : KCurve Om F f), KSmooth f g → ∀ a b : Om, b ^ 2 = aeval a f → ∃ V, C.IsFirstChartPoint V a b

end K
end PadicSections

end
