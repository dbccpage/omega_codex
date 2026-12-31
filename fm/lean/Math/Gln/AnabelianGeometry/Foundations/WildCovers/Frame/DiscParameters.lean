import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.FixedPoints

namespace PadicSections
namespace Y

open PadicSections.B

def WildCurveFrame.HasDiscParameters {q : ℕ} [Fact q.Prime] (C : WildCurveFrame q) : Prop :=
  C.FramePointsFixed ∧ (∃ S : Finset C.E, C.K' = Subfield.closure (S : Set C.E)) ∧ C.tx 0 = 0 ∧
  (∀ ε : ℝ, 0 < ε → ∃ c ∈ C.K', ‖C.io c - C.tt‖ < ε) ∧
  C.W0.deg = 1 ∧ IsUnif C.W0 (C.G.red C.t0) ∧
  ∀ (c : (PadicComplexInt q).comap C.io) (hc : algebraMap C.E C.FZ (c : C.E) ∈ C.G.discRing2 C.W0),
    C.ex0 ⟨algebraMap C.E C.FZ (c : C.E), hc⟩ = PowerSeries.C c

def KummerCoverAtZeroData.HasUniformizerConditions {q : ℕ} [Fact q.Prime] {C : WildCurveFrame q} (L : KummerCoverAtZeroData C) : Prop :=
  L.W.deg = 1 ∧ IsUnif L.W (C.G.red L.t) ∧
  ∀ (c : (PadicComplexInt q).comap C.io) (hc : algebraMap C.E C.FZ (c : C.E) ∈ C.G.discRing2 L.W),
    L.ex ⟨algebraMap C.E C.FZ (c : C.E), hc⟩ = PowerSeries.C c

end Y
end PadicSections
