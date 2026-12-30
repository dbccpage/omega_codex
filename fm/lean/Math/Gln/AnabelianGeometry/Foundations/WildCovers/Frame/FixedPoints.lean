import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.Defs

namespace PadicSections
namespace Y

open PadicSections.B

def WildCurveFrame.FramePointsFixed {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) : Prop :=
  ∀ (i : ℕ) (γ : C.Γ), HPlace.push (C.act γ) (C.xs i) = C.xs i

end Y
end PadicSections
