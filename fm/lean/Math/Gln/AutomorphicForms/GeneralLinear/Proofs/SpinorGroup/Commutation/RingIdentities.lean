import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorCommutation

variable {M : Type} [Ring M]

theorem one_add_mul_comm_of_anticomm {p r g : M} (hp : p * g = -(g * p)) (hr : r * g = -(g * r)) : (1 + p * r) * g = g * (1 + p * r) := by
  linear_combination (norm := noncomm_ring) p * hr - hp * r

theorem mul_one_add_mul_of_intertwines {u A A' B B' : M} (h1 : u * A = A' * u) (h2 : u * B = B' * u) : u * (1 + A * B) = (1 + A' * B') * u := by
  linear_combination (norm := noncomm_ring) h1 * B + A' * h2

theorem move {p E A E' q : M} (hc : (A * p + p * A) * E = E') (hAE : E * A = -(A * E)) (hq : E' * (p * E) = -q)
    (hq0 : q * (p * E) = 0) : (1 + p * E) * A = (A - E' - q) * (1 + p * E) := by
  linear_combination (norm := noncomm_ring) p * hAE - hc + hq + hq0

theorem moveEps {p E : M} (hEE : E * E = 1) (hpE : E * p = -(p * E)) (hpp : p * p = 0) :
    (1 + p * E) * E = (E + (p + p)) * (1 + p * E) := by
  linear_combination (norm := noncomm_ring) 2 * (p * hEE) - hpE * E - 2 * (hpp * E)

theorem one_add_add_eq_mul_of_mul_eq_zero {X Y : M} (h : X * Y = 0) : 1 + (X + Y) = (1 + X) * (1 + Y) := by
  linear_combination (norm := noncomm_ring) -h

theorem one_add_add_add_eq_mul_of_mul_eq_zero {X Y Z : M} (h12 : X * Y = 0) (h13 : X * Z = 0) (h23 : Y * Z = 0) :
    1 + (X + Y + Z) = (1 + X) * (1 + Y) * (1 + Z) := by
  linear_combination (norm := noncomm_ring) -h12 - h13 - h23 - h12 * Z

theorem mul_mul_mul_eq_zero_of_right_anticomm {a b C : M} (hC : C * C = 0) (h : C * b = -(b * C)) : (a * C) * (b * C) = 0 := by
  linear_combination (norm := noncomm_ring) a * h * C - a * b * hC

theorem mul_mul_mul_eq_zero_of_left_anticomm {A b b' : M} (hA : A * A = 0) (h : b * A = -(A * b)) : (A * b) * (A * b') = 0 := by
  linear_combination (norm := noncomm_ring) A * h * b' - hA * b * b'

theorem one_add_sub_mul_eq_prod_of_anticomm {A r E : M} (hAA : A * A = 0) (hrr : r * r = 0) (hEE : E * E = 1) (hEr : E * r = -(r * E))
    (hEA : E * A = -(A * E)) (hAr : A * r = -(r * A)) :
    1 + (A - r) * E = (1 + A * E) * (1 + (-r) * E) * (1 + (-A) * r) := by
  have h1 : A * E * r * E = -(A * r) := by
    linear_combination (norm := noncomm_ring) A * hEr * E - A * r * hEE
  have h2 : A * E * A * r = 0 := by
    linear_combination (norm := noncomm_ring) A * hEA * r - hAA * E * r
  have h3 : r * E * A * r = 0 := by
    linear_combination (norm := noncomm_ring) r * E * hAr - r * hEr * A + hrr * E * A
  have h4 : A * r * A * r = 0 := by
    linear_combination (norm := noncomm_ring) A * hAr * r - hAA * r * r
  linear_combination (norm := noncomm_ring) h1 + h2 - h3 - h1 * (A * r) + h4

end GeneralLinearForms.Proofs₂.SpinorCommutation
