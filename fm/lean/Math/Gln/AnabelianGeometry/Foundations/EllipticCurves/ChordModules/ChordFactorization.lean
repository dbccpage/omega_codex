import Mathlib
namespace PadicSections.G.LocalCurveModels

section D
variable {R : Type} [CommRing R] (X Y x1 y1 x2 y2 m la xc yc β I1 I2 Ic : R)

theorem legendre_cubic_sub_line_sq_eq_prod (e1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la)) (e2 : y2 ^ 2 = x2 * (x2 - 1) * (x2 - la))
    (hm : m * (x1 - x2) = y1 - y2) (hβ : (x1 - x2) * β = 1) (hxc : xc = m ^ 2 + 1 + la - x1 - x2) :
    X * (X - 1) * (X - la) - (m * (X - x2) + y2) ^ 2 = (X - x1) * (X - x2) * (X - xc) := by
  subst hxc
  have h : (x1 - x2) * (X * (X - 1) * (X - la) - (m * (X - x2) + y2) ^ 2 -
      (X - x1) * (X - x2) * (X - (m ^ 2 + 1 + la - x1 - x2))) = 0 := by
    linear_combination -(X - x2) * e1 - (X - x2) * (y1 + m * (x1 - x2) + y2) * hm + (X - x1) * e2
  linear_combination β * h - (X * (X - 1) * (X - la) - (m * (X - x2) + y2) ^ 2 -
      (X - x1) * (X - x2) * (X - (m ^ 2 + 1 + la - x1 - x2))) * hβ

theorem legendre_cubic_chord_quadratic_factor (e1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la)) (e2 : y2 ^ 2 = x2 * (x2 - 1) * (x2 - la))
    (hm : m * (x1 - x2) = y1 - y2) (hβ : (x1 - x2) * β = 1) :
    X * (X - 1) * (X - la) + y1 * y2 - (y1 + y2) * (m * (X - x2) + y2) =
      (X + (x1 + x2 - 1 - la)) * (X - x1) * (X - x2) := by
  have h : (x1 - x2) * (X * (X - 1) * (X - la) + y1 * y2 - (y1 + y2) * (m * (X - x2) + y2) -
      (X + (x1 + x2 - 1 - la)) * (X - x1) * (X - x2)) = 0 := by
    linear_combination -(X - x2) * e1 - (X - x2) * (y1 + y2) * hm + (X - x1) * e2
  linear_combination β * h - (X * (X - 1) * (X - la) + y1 * y2 - (y1 + y2) * (m * (X - x2) + y2) -
      (X + (x1 + x2 - 1 - la)) * (X - x1) * (X - x2)) * hβ

theorem chord_function_diff_mul_eq_line (hm : m * (x1 - x2) = y1 - y2) (hβ : (x1 - x2) * β = 1)
    (hI1 : (X - x1) * I1 = 1) (hI2 : (X - x2) * I2 = 1) :
    β * ((Y + y1) * I1 - (Y + y2) * I2) * ((X - x1) * (X - x2)) = Y + (m * (X - x2) + y2) := by
  linear_combination β * (Y + y1) * (X - x2) * hI1 - β * (Y + y2) * (X - x1) * hI2 + Y * hβ
    + X * (-β * hm + m * hβ) + x2 * (β * hm - m * hβ) + y2 * hβ

theorem chord_mul_inverse_eq_one (H1 : Y ^ 2 = X * (X - 1) * (X - la)) (e1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la))
    (e2 : y2 ^ 2 = x2 * (x2 - 1) * (x2 - la)) (hm : m * (x1 - x2) = y1 - y2) (hβ : (x1 - x2) * β = 1)
    (hxc : xc = m ^ 2 + 1 + la - x1 - x2)
    (hI1 : (X - x1) * I1 = 1) (hI2 : (X - x2) * I2 = 1) (hIc : (X - xc) * Ic = 1) :
    (Y - m * (X - x2) - y2) * (β * ((Y + y1) * I1 - (Y + y2) * I2) * Ic) = 1 := by
  have hL : (Y - m * (X - x2) - y2) * (Y + (m * (X - x2) + y2)) = (X - x1) * (X - x2) * (X - xc) := by
    linear_combination H1 + legendre_cubic_sub_line_sq_eq_prod X x1 y1 x2 y2 m la xc β e1 e2 hm hβ hxc
  have hd := chord_function_diff_mul_eq_line X Y x1 y1 x2 y2 m β I1 I2 hm hβ hI1 hI2
  linear_combination Ic * (I1 * I2 * ((Y - m * (X - x2) - y2) * hd + hL) -
    ((Y - m * (X - x2) - y2) * (β * ((Y + y1) * I1 - (Y + y2) * I2)) - (X - xc)) * ((X - x2) * I2 * hI1 + hI2)) + hIc

theorem chord_function_eq_of_diff (hβ : (x1 - x2) * β = 1) (hI1 : (X - x1) * I1 = 1) (hI2 : (X - x2) * I2 = 1) :
    (Y + y1) * I1 = β * (y2 - y1) + β * (X - x2) * ((Y + y1) * I1 - (Y + y2) * I2) := by
  linear_combination -((Y + y1) * I1) * hβ - β * (Y + y1) * hI1 + β * (Y + y2) * hI2

theorem chord_function_mul_eq (H1 : Y ^ 2 = X * (X - 1) * (X - la)) (e1 : y1 ^ 2 = x1 * (x1 - 1) * (x1 - la))
    (e2 : y2 ^ 2 = x2 * (x2 - 1) * (x2 - la)) (hm : m * (x1 - x2) = y1 - y2) (hβ : (x1 - x2) * β = 1)
    (hI1 : (X - x1) * I1 = 1) (hI2 : (X - x2) * I2 = 1) :
    (Y + y1) * I1 * ((Y + y2) * I2) = (X + (x1 + x2 - 1 - la)) + β * (y1 + y2) * ((Y + y1) * I1 - (Y + y2) * I2) := by
  have hQ := legendre_cubic_chord_quadratic_factor X x1 y1 x2 y2 m la β e1 e2 hm hβ
  have hd := chord_function_diff_mul_eq_line X Y x1 y1 x2 y2 m β I1 I2 hm hβ hI1 hI2
  have hZ : ((Y + y1) * I1 * ((Y + y2) * I2) - (X + (x1 + x2 - 1 - la)) -
      β * (y1 + y2) * ((Y + y1) * I1 - (Y + y2) * I2)) * ((X - x1) * (X - x2)) = 0 := by
    linear_combination (Y + y1) * (Y + y2) * ((X - x2) * I2 * hI1 + hI2) + H1 + hQ - (y1 + y2) * hd
  linear_combination I1 * I2 * hZ - ((Y + y1) * I1 * ((Y + y2) * I2) - (X + (x1 + x2 - 1 - la)) -
      β * (y1 + y2) * ((Y + y1) * I1 - (Y + y2) * I2)) * ((X - x2) * I2 * hI1 + hI2)
end D

end PadicSections.G.LocalCurveModels
