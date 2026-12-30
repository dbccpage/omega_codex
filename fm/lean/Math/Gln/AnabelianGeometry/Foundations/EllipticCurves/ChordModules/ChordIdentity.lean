import Mathlib
namespace PadicSections.G.LocalCurveModels

theorem chord_shift_mul_function_eq {R : Type} [CommRing R] (X Y x0 y0 xc yc la v μ Ic I0 : R)
    (H1 : Y ^ 2 = X * (X - 1) * (X - la)) (H2 : y0 ^ 2 = x0 * (x0 - 1) * (x0 - la))
    (H3 : yc ^ 2 = xc * (xc - 1) * (xc - la)) (Hv : (y0 + yc) * v = 1) (hμ : μ = -(x0 - xc) * v)
    (Hc : (X - xc) * Ic = 1) (H0 : (X - x0) * I0 = 1) :
    (1 + μ * ((Y + yc) * Ic)) * ((Y + y0) * I0) = (Y + yc) * Ic + μ * (X + (xc + x0 - 1 - la)) := by
  subst hμ
  linear_combination (Ic * I0) * ((-(x0 - xc) * v) * H1 + X * v * (H2 - H3) - X * (y0 - yc) * Hv
      - Y * (x0 - xc) * Hv + (xc * y0 - x0 * yc) * Hv - xc * v * H2 + x0 * v * H3)
    - I0 * (Y + y0) * Hc + Ic * (Y + yc) * H0
    + (-(x0 - xc) * v) * (X + (xc + x0 - 1 - la)) * (Hc + H0 + ((X - x0) * I0 - 1) * Hc)

end PadicSections.G.LocalCurveModels
