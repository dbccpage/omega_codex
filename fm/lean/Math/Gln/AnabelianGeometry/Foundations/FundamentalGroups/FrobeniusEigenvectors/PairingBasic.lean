import Mathlib

namespace PadicSections
namespace G

section
variable {X k : Type} [AddCommGroup X] [Field k] {N : ℕ} {e : X → X → k}

theorem pairing_ne_zero₂ (hN : 1 ≤ N) (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    {x y : X} (hx : N • x = 0) (hy : N • y = 0) : e x y ≠ 0 := by
  intro h0
  have := h1 x y hx hy
  rw [h0, zero_pow (by omega)] at this
  exact zero_ne_one this

theorem pairing_zero_left₄ (hN : 1 ≤ N) (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    {y : X} (hy : N • y = 0) : e 0 y = 1 := by
  have h0 : N • (0 : X) = 0 := smul_zero _
  have := h2 0 0 y h0 h0 hy
  rw [add_zero] at this
  have hne := pairing_ne_zero₂ hN h1 h0 hy
  have : e 0 y * 1 = e 0 y * e 0 y := by rw [mul_one]; exact this
  exact (mul_left_cancel₀ hne this).symm

theorem pairing_nsmul_left₂ (hN : 1 ≤ N) (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    {x y : X} (hx : N • x = 0) (hy : N • y = 0) (m : ℕ) : e (m • x) y = e x y ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero]; exact pairing_zero_left₄ hN h1 h2 hy
  | succ m ih =>
    have hmx : N • (m • x) = 0 := by rw [smul_comm, hx, smul_zero]
    rw [succ_nsmul, h2 _ _ _ hmx hx hy, ih, pow_succ]

theorem pairing_neg_left (hN : 1 ≤ N) (h1 : ∀ x y : X, N • x = 0 → N • y = 0 → e x y ^ N = 1)
    (h2 : ∀ x x' y : X, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y)
    {x y : X} (hx : N • x = 0) (hy : N • y = 0) : e (-x) y = (e x y)⁻¹ := by
  have hnx : N • (-x) = 0 := by rw [smul_neg, hx, neg_zero]
  have := h2 x (-x) y hx hnx hy
  rw [add_neg_cancel, pairing_zero_left₄ hN h1 h2 hy] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem rootOfUnity_eq_of_pow_coprime_eq {a b : k} {q : ℕ} (hN : 1 ≤ N) (hc : Nat.Coprime q N) (ha : a ^ N = 1) (hb : b ^ N = 1)
    (hab : a ^ q = b ^ q) : a = b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hb; exact zero_ne_one hb
  have hu1 : (a * b⁻¹) ^ q = 1 := by rw [mul_pow, hab, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0)]
  have hu2 : (a * b⁻¹) ^ N = 1 := by rw [mul_pow, ha, inv_pow, hb, inv_one, mul_one]
  have := (pow_gcd_eq_one).2 ⟨hu1, hu2⟩
  rw [hc, pow_one] at this
  exact (mul_inv_eq_one₀ hb0).1 this

end

end G
end PadicSections
