import Mathlib

namespace PadicSections
namespace G

theorem kummer_quotient_pow_eq_primitiveRoot_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (ga x : Ω ≃ₐ[K] Ω)
    (w w' ζ : Ω) (k j : ℕ) (hw' : w' ^ k = w) (hw0 : w ≠ 0)
    (hK : (ga * x * ga⁻¹) w = ζ ^ j * w) :
    ga ((x (ga⁻¹ w') / ga⁻¹ w') ^ k) = ζ ^ j := by
  rw [map_pow, map_div₀]
  have e1 : ga (ga⁻¹ w') = w' := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e2 : ga (x (ga⁻¹ w')) = (ga * x * ga⁻¹) w' := by
    simp only [AlgEquiv.mul_apply]
  rw [e1, e2, div_pow, ← map_pow, hw', hK]
  field_simp

theorem primitiveRoot_pow_val_add₄ {M : Type} [CommMonoid M] {ζ : M} {r : ℕ} [NeZero r]
    (hζ : IsPrimitiveRoot ζ r) (a b : ZMod r) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← pow_mod_orderOf]
  rw [← hζ.eq_orderOf]

theorem primitiveRoot_pow_val_injective₂ {M : Type} [CommMonoid M] {ζ : M} {r : ℕ} [NeZero r]
    (hζ : IsPrimitiveRoot ζ r) (a b : ZMod r) (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  have := hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h
  exact ZMod.val_injective r this

end G
end PadicSections
