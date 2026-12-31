import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part02

noncomputable section

namespace PadicSections.G.DerivationKernelIntermediateField

variable {k F M : Type} [Field k] [Field F] [Algebra k F] [Field M]

theorem d_zero (D : F → M) (hadd : ∀ x y, D (x + y) = D x + D y) : D 0 = 0 := by
  have := hadd 0 0
  rw [add_zero] at this
  linear_combination -this

theorem d_one (e : F →+* M) (D : F → M) (hmul : ∀ x y, D (x * y) = e x * D y + e y * D x) :
    D 1 = 0 := by
  have := hmul 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

def derivationKernelField₃ (e : F →+* M) (D : F → M) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = e x * D y + e y * D x)
    (hk : ∀ c, D (algebraMap k F c) = 0) : IntermediateField k F where
  carrier := {x | D x = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [hmul, ha, hb]
    ring
  one_mem' := d_one e D hmul
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [hadd, ha, hb, add_zero]
  zero_mem' := d_zero D hadd
  algebraMap_mem' := hk
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : x = 0
    · rw [h, inv_zero]
      exact d_zero D hadd
    · have h1 := hmul x x⁻¹
      rw [mul_inv_cancel₀ h, hx, mul_zero, add_zero, d_one e D hmul] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left ((map_ne_zero e).mpr h)

theorem d_aeval (e : F →+* M) (D : F → M) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = e x * D y + e y * D x) (K0 : IntermediateField k F)
    (hK0 : ∀ c : K0, D c = 0) (x : F) (Q : Polynomial K0) :
    D (Polynomial.aeval x Q) = e (Polynomial.aeval x (Polynomial.derivative Q)) * D x := by
  induction Q using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul]
    exact hK0 a
  | add p q hp hq =>
    rw [map_add, hadd, hp, hq, Polynomial.derivative_add, map_add, map_add, add_mul]
  | monomial n a ih =>
    have h1 : Polynomial.C a * Polynomial.X ^ (n + 1) =
        (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [h1, map_mul, hmul, ih, Polynomial.derivative_mul (f := Polynomial.C a * Polynomial.X ^ n) (g := Polynomial.X),
      Polynomial.derivative_X]
    simp only [map_add, map_mul, Polynomial.aeval_X, mul_one]
    ring
