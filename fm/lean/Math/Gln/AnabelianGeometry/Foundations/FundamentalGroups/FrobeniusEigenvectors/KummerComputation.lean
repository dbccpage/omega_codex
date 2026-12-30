import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsOfUnity

namespace PadicSections
namespace G

theorem kummer_exponent_congr_zmod {E : Type} [Field E] {n : ℕ} [NeZero n] {Z : E}
    (hZ : IsPrimitiveRoot Z n) (Ψ x x' : E ≃+* E) (Q1 le : ℕ) (hΨZ : Ψ Z = Z ^ Q1)
    (hxZ : x Z = Z) (hconj : ∀ y, x' (Ψ y) = Ψ (x y))
    (F0 G G0 W : E) (hF0 : F0 ≠ 0) (hG : G ≠ 0) (hG0 : G0 ≠ 0)
    (hxW : x W = W) (hw : F0 ^ le = G0 ^ Q1 * G⁻¹ * W ^ n)
    (a b b' a0 : ℕ)
    (yf yg y0 : E) (hyf : yf ^ n = F0) (hyg : yg ^ n = G) (hy0 : y0 ^ n = G0)
    (hxf : x yf = Z ^ a * yf) (hxg : x yg = Z ^ b * yg) (hx0 : x y0 = Z ^ a0 * y0)
    (hx'g : x' (Ψ y0) = Z ^ b' * Ψ y0) :
    ((a * le + b : ℕ) : ZMod n) = (b' : ZMod n) := by
  have hn : n ≠ 0 := NeZero.ne n
  have ne_of_pow : ∀ {y Y : E}, y ^ n = Y → Y ≠ 0 → y ≠ 0 := fun {y Y} h hY h0 => by
    rw [h0, zero_pow hn] at h; exact hY h.symm
  have hyf0 := ne_of_pow hyf hF0
  have hyg0 := ne_of_pow hyg hG
  have hy00 := ne_of_pow hy0 hG0
  have hW0 : W ≠ 0 := by
    rintro rfl
    rw [zero_pow hn, mul_zero] at hw
    exact pow_ne_zero _ hF0 hw
  set P := yf ^ le * yg with hP
  set R := y0 ^ Q1 * W with hR
  have hR0 : R ≠ 0 := mul_ne_zero (pow_ne_zero _ hy00) hW0
  have hP0 : P ≠ 0 := mul_ne_zero (pow_ne_zero _ hyf0) hyg0
  have hPR : P ^ n = R ^ n := by
    rw [hP, hR, mul_pow, mul_pow, ← pow_mul, mul_comm le n, pow_mul, hyf, hyg, ← pow_mul,
      mul_comm Q1 n, pow_mul, hy0, hw]
    field_simp
  obtain ⟨i, hi⟩ := exists_eq_primitiveRoot_pow_mul_of_pow_eq hZ hR0 hPR
  have hxP : x P = Z ^ (a * le + b) * P := by
    rw [hP, map_mul, map_pow, hxf, hxg, pow_add, pow_mul]; ring
  have hxR : x R = Z ^ (a0 * Q1) * R := by
    rw [hR, map_mul, map_pow, hx0, hxW, pow_mul]; ring
  have h1 : Z ^ (a * le + b) * P = Z ^ (a0 * Q1) * P := by
    rw [← hxP, hi, map_mul, map_pow, hxZ, hxR]; ring
  have h1' : Z ^ (a * le + b) = Z ^ (a0 * Q1) := mul_right_cancel₀ hP0 h1
  have hΨ0 : Ψ y0 ≠ 0 := by
    intro h; exact hy00 (Ψ.injective (h.trans (map_zero Ψ).symm))
  have h2 : Z ^ b' * Ψ y0 = Z ^ (a0 * Q1) * Ψ y0 := by
    rw [← hx'g, hconj, hx0, map_mul, map_pow, hΨZ, ← pow_mul, mul_comm Q1 a0]
  have h2' : Z ^ b' = Z ^ (a0 * Q1) := mul_right_cancel₀ hΨ0 h2
  exact (primitiveRoot_pow_eq_pow_iff_zmod hZ _ _).1 (h1'.trans h2'.symm)

end G
end PadicSections
