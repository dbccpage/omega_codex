import Mathlib


noncomputable section

namespace PadicSections
namespace G
namespace CommutatorFieldIdentity



theorem comm_alg {Om : Type} [Field Om] (z1 z2 s1 s2 V1 V2 V3 V4 b b1 b2 b3 b4 : Om)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0) (hb4 : b4 ≠ 0)
    (key : V1 * V3 * b4 = V2 * V4 * b3) :
    s1 * V1 * b / b1 * (z1 * z2 * s2 * V3 * b1 / b3) =
      z1 * (s2 * V2 * b / b2 * (z2 * s1 * V4 * b2 / b4)) := by
  rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero hb1 hb3)
    (mul_ne_zero hb2 hb4)]
  linear_combination (z1 * z2 * s1 * s2 * b * b1 * b2) * key

end CommutatorFieldIdentity
end G
end PadicSections
