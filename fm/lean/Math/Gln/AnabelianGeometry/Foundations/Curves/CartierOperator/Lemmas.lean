import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ExactForms
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.CartierIndex

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_mul_mod_eq_of_coprime₂ {p n j : ℕ} (hn : 0 < n) (hc : Nat.Coprime p n) (hj : j < n) :
    ∃ s < n, (p * s) % n = j := by
  haveI : NeZero n := ⟨hn.ne'⟩
  refine ⟨(((p : ZMod n)⁻¹ * j : ZMod n)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
    ZMod.coe_mul_inv_eq_one p hc, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

theorem differential_pow_char_mul {k F : Type} [Field k] [Field F] [Algebra k F] (p : ℕ) [CharP F p]
    (x g : F) : dd (k := k) (x ^ p * g) = x ^ p • dd (k := k) g := by
  rw [dd, Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero]

theorem ord_inv_eq_neg_of_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F]
    (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ x : F, x ≠ 0 → ∃ D : HDiv k F, IsDivOf k F x D) {x : F} (hx : x ≠ 0)
    (V : HPlace k F) : PadicSections.V.PlaceOrder₂ V x⁻¹ = - PadicSections.V.PlaceOrder₂ V x := by
  have h := PadicSections.V.placeOrder_mul₂ hU hD hx (inv_ne_zero hx) V
  rw [mul_inv_cancel₀ hx] at h
  have h1 := PadicSections.V.placeOrder_pow hU hD hx 0 V
  rw [pow_zero] at h1
  rw [h1] at h
  push_cast at h
  linarith

end G
end PadicSections

end
