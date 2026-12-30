import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem rankTwo_functionalEquation_rescale_identity {F : Type} [Field F] (sq G G' X Y P : F) (z g e : ℤ) (hs : sq ≠ 0)
    (hP : P = (sq ^ (2 * (g - 1)) * G') ^ 2) (hGG : G * G' = sq ^ (2 * e))
    (hY : Y * P = sq ^ (2 * (2 * (2 * g - 2 + e) - z)) * X) :
    G * sq ^ (2 * (-z)) * (sq ^ z * X) =
      G' * sq ^ (2 * (-(2 * (2 * g - 2 + e) - z))) * (sq ^ (2 * (2 * g - 2 + e) - z) * Y) := by
  have hk : ∀ k m : ℤ, sq ^ (k * m) = (sq ^ m) ^ k := fun k m => by rw [mul_comm, zpow_mul]
  set a := sq ^ z with ha
  set b := sq ^ (g - 1) with hb
  set d := sq ^ e with hd
  have ha0 : a ≠ 0 := zpow_ne_zero _ hs
  have hb0 : b ≠ 0 := zpow_ne_zero _ hs
  have hd0 : d ≠ 0 := zpow_ne_zero _ hs
  have e1 : sq ^ (2 * (-z)) = (a ^ 2)⁻¹ := by
    rw [show 2 * (-z) = (-2) * z by ring, hk, zpow_neg]; norm_cast
  have e2 : sq ^ (2 * (-(2 * (2 * g - 2 + e) - z))) = a ^ 2 * ((b ^ 8)⁻¹ * (d ^ 4)⁻¹) := by
    rw [show 2 * (-(2 * (2 * g - 2 + e) - z)) = 2 * z + ((-8) * (g - 1) + (-4) * e) by ring,
      zpow_add₀ hs, zpow_add₀ hs, hk, hk, hk, zpow_neg, zpow_neg]; norm_cast
  have e3 : sq ^ (2 * (2 * g - 2 + e) - z) = b ^ 4 * d ^ 2 * (a ^ 1)⁻¹ := by
    rw [show 2 * (2 * g - 2 + e) - z = 4 * (g - 1) + 2 * e + (-1) * z by ring,
      zpow_add₀ hs, zpow_add₀ hs, hk, hk, hk, zpow_neg]; norm_cast
  have e4 : sq ^ (2 * (2 * (2 * g - 2 + e) - z)) = b ^ 8 * d ^ 4 * (a ^ 2)⁻¹ := by
    rw [show 2 * (2 * (2 * g - 2 + e) - z) = 8 * (g - 1) + 4 * e + (-2) * z by ring,
      zpow_add₀ hs, zpow_add₀ hs, hk, hk, hk, zpow_neg]; norm_cast
  have e5 : sq ^ (2 * (g - 1)) = b ^ 2 := by rw [hk]; norm_cast
  have e6 : sq ^ (2 * e) = d ^ 2 := by rw [hk]; norm_cast
  rw [e1, e2, e3]
  rw [e4, hP, e5] at hY
  rw [e6] at hGG
  have hG'0 : G' ≠ 0 := by
    rintro rfl; rw [mul_zero] at hGG; exact pow_ne_zero 2 hd0 hGG.symm
  have hG : G = d ^ 2 / G' := by field_simp; linear_combination hGG
  have hYv : Y = b ^ 8 * d ^ 4 * (a ^ 2)⁻¹ * X / (b ^ 2 * G') ^ 2 := by
    field_simp; field_simp at hY; linear_combination hY
  rw [hG, hYv]
  field_simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
