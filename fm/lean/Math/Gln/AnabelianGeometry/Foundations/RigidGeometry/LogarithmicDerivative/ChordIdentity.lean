import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.PointModule
noncomputable section
namespace PadicSections.G.LocalCurveModels
section
variable {K : Type} [CommRing K]

theorem one_sub_slope_mul_chord_function (X Y x0 y0 x1 y1 m w la v0 v1 : K) (hY : Y ^ 2 = X * (X - 1) * (X - la))
    (hy0 : y0 ^ 2 = x0 * (x0 - 1) * (x0 - la)) (hy1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la)) (hm : m * (y0 + y1) = x1 - x0)
    (hw : w * (y0 + y1) = 1) (hv0 : (X - x0) * v0 = 1) (hv1 : (X - x1) * v1 = 1) :
    (1 - m * ((Y + y0) * v0)) * ((Y + y1) * v1) = (Y + y0) * v0 - m * (X + x0 + x1 - 1 - la) := by
  set F1 := x0 ^ 2 + (x1 - 1 - la) * x0 + (x1 ^ 2 - (1 + la) * x1 + la) with hF1
  have hRF : y1 - y0 = m * F1 := by
    have h2 : (m * F1 - (y1 - y0)) * (y0 + y1) = 0 := by
      rw [hF1]; linear_combination (x0 ^ 2 + (x1 - 1 - la) * x0 + (x1 ^ 2 - (1 + la) * x1 + la)) * hm - hy1 + hy0
    have := congrArg (· * w) h2
    simp only [zero_mul] at this
    linear_combination -this + (m * F1 - (y1 - y0)) * hw
  have hP : (X - x0) * (Y + y1) - m * (Y + y0) * (Y + y1) - (X - x1) * (Y + y0) +
      m * (X + x0 + x1 - 1 - la) * (X - x0) * (X - x1) = 0 := by
    rw [hF1] at hRF
    linear_combination (-(Y + y0)) * hm + (X - x0) * hRF - m * hY + m * hy0
  linear_combination (v0 * v1) * hP - ((Y + y1) * v1) * hv0 + ((Y + y0) * v0) * hv1 - m * (X + x0 + x1 - 1 - la) * ((X - x1) * v1) * hv0
    - m * (X + x0 + x1 - 1 - la) * hv1
end
end PadicSections.G.LocalCurveModels
