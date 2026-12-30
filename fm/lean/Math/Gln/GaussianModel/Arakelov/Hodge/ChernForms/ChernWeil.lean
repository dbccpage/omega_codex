import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing

namespace Arakelov.Hodge
open Matrix
open scoped Kronecker

structure Calculus (A : Type) [Ring A] [Algebra ℂ A] where
  d : A →ₗ[ℂ] A
  par : A →ₐ[ℂ] A
  d_mul (a b) : d (a * b) = d a * b + par a * d b
  d_d (a) : d (d a) = 0
  par_d (a) : par (d a) = -d (par a)

namespace Calculus
attribute [simp] d_d par_d
variable {A : Type} [Ring A] [Algebra ℂ A] (C : Calculus A) {q u v a : A} {τ : A →ₗ[ℂ] ℂ}

@[simp] theorem d_one : C.d 1 = 0 := by simpa using C.d_mul 1 1

structure IsTrace (τ : A →ₗ[ℂ] ℂ) : Prop where
  closed (x) : τ (C.d x) = 0
  even {x} (y) : C.par x = x → τ (x * y) = τ (y * x)
  odd {x y} : C.par x = -x → C.par y = -y → τ (x * y) = -τ (y * x)

def curvature₂ (q : A) := q * C.d q * C.d q

variable {C}

theorem d_idem (e : C.par q = q) (i : q * q = q) : C.d q * q = C.d q - q * C.d q := eq_sub_of_add_eq (by simpa [e, i] using (C.d_mul q q).symm)

theorem curvature_mul_idempotent (e : C.par q = q) (i : q * q = q) : C.curvature₂ q * q = C.curvature₂ q := by
  rw [curvature₂, mul_assoc, d_idem e i, mul_sub, ← mul_assoc, mul_assoc q _ q, d_idem e i, mul_sub, ← mul_assoc, i]; simp

theorem IsTrace.constant (h : C.IsTrace τ) (e : C.par q = q) (i : q * q = q) (o : C.par a = -a) (l : q * a = a) (r : a * q = a) (k : ℕ) :
    τ ((C.curvature₂ q + q * C.d a * q + a * a) ^ (k + 1)) = τ (C.curvature₂ q ^ (k + 1)) := by
  let F (t : ℂ) := C.curvature₂ q + t • (q * C.d a * q) + (t * t) • (a * a)
  suffices ∀ t, HasDerivAt (fun t => τ (F t ^ (k + 1))) 0 t by simpa [F] using is_const_of_deriv_eq_zero (fun t => (this t).differentiableAt) (fun t => (this t).deriv) 1 0
  intro t
  have even : C.par (F t) = F t := by simp [F, curvature₂, e, o]
  have left : q * F t = F t := by simp [F, curvature₂, mul_add, ← mul_assoc, i, l]
  have right : F t * q = F t := by simp [F, add_mul, curvature_mul_idempotent e i, mul_assoc, i, r]
  have z : q * C.d q * q = 0 := by rw [mul_assoc, d_idem e i, mul_sub, ← mul_assoc, i, sub_self]
  have bianchi : q * C.d (F t) * q = t • (F t * a - a * F t) := by
    have x := congr(q * C.d q * $(C.d_mul q a) * q)
    have y := congr(q * $(C.d_mul a q) * C.d q * q)
    have w := congr(a * $(curvature_mul_idempotent e i))
    have cancel {x y z : A} (h : x * y = z) (w) : w * x * y = w * z := by rw [mul_assoc, h]
    have z' (w : A) : w * q * C.d q * q = 0 := by simpa [mul_assoc] using congr(w * $z)
    simp [curvature₂, e, o, l, r, mul_add, add_mul, ← mul_assoc, z, z'] at x y w
    simp [F, curvature₂, C.d_mul, e, o, mul_add, add_mul, ← mul_assoc, z, i, l, r, cancel l, cancel r, x, y, w]
    rw [show q * C.d q * C.d q * C.d q * q = 0 by rw [← curvature₂, ← curvature_mul_idempotent e i, z']]; module
  have pow (k : ℕ) : q * C.d (F t ^ k) * q = t • (F t ^ k * a - a * F t ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have : q * C.d (F t ^ (k + 1)) * q = q * C.d (F t ^ k) * q * F t + F t ^ k * (q * C.d (F t) * q) := by
        simp only [pow_succ, C.d_mul, map_pow, even, mul_add, add_mul, mul_assoc, left, right, (Commute.pow_right (left.trans right.symm) k).left_comm]
      rw [this, ih, bianchi]; simp [pow_succ, mul_sub, sub_mul, mul_assoc, ← smul_add]
  let G := q * C.d a * q + (2 * t) • (a * a)
  have zero : τ (G * F t ^ k) = 0 := by
    have x := h.closed (a * F t ^ k)
    have y := congr(τ (a * $(pow k)))
    rw [← mul_assoc, ← h.even _ e, ← mul_assoc, l, ← mul_assoc, r, mul_smul_comm, mul_sub, map_smul, map_sub, h.odd o (y := _ * a) (by simp [even, o]),
      mul_assoc, h.even (x := F t ^ k) _ (by simp [even]), ← mul_assoc] at y
    rw [add_mul, map_add, mul_assoc, (Commute.pow_right (left.trans right.symm) k).eq, ← mul_assoc, ← h.even _ e]
    have w := congr(τ ($(C.d_mul q a) * F t ^ k))
    have : τ (C.d q * a * F t ^ k) = 0 := by
      rw [← r, ← mul_assoc, mul_assoc, (Commute.pow_right (left.trans right.symm) k).eq, ← mul_assoc, ← h.even _ e, ← l]; simp [← mul_assoc, z]
    simp [C.d_mul, o, l, e, add_mul, ← mul_assoc, i] at x y w ⊢
    linear_combination x + y - w - this
  have expand (n : ℕ) : ∃ D, (∀ y, HasDerivAt (fun s => τ (F s ^ n * y)) (τ (D * y)) t) ∧ ∀ m, n + m = k + 1 → τ (D * F t ^ m) = 0 := by
    induction n with
    | zero => exact ⟨0, by simp [hasDerivAt_const]⟩
    | succ n ih =>
      obtain ⟨D, d, z⟩ := ih
      refine ⟨D * F t + F t ^ n * G, fun y => ?_, fun m s => ?_⟩
      · convert! ((d (C.curvature₂ q * y)).add ((hasDerivAt_id' t).mul (d (q * C.d a * q * y)))).add (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul (d (a * a * y))) using 1
        · ext s; simp [pow_succ, F, mul_add, add_mul, mul_assoc]
        · simp [F, G, mul_add, add_mul, mul_assoc]; ring
      · rw [add_mul, map_add, mul_assoc, ← pow_succ', z _ (by omega), mul_assoc, h.even _ (by simp [even]), mul_assoc, ← pow_add, show m + n = k by omega, zero, add_zero]
  obtain ⟨D, d, z⟩ := expand (k + 1)
  simpa [show τ D = 0 by simpa using z 0 rfl] using d 1

theorem IsTrace.trace_curvature_pow_mul_comm (h : C.IsTrace τ) (eu : C.par u = u) (ev : C.par v = v) (hu : u * (v * u) = u) (hv : v * u * v = v) (k : ℕ) :
    τ (C.curvature₂ (u * v) ^ (k + 1)) = τ (C.curvature₂ (v * u) ^ (k + 1)) := by
  generalize vu : v * u = q at hu hv
  have e : C.par q = q := by simp [← vu, eu, ev]
  have i : q * q = q := by rw [← vu, mul_assoc, vu, hu, vu]
  obtain ⟨a, ha⟩ : ∃ a, a = v * C.d u * q := ⟨_, rfl⟩
  have l : q * a = a := by simp [ha, ← mul_assoc, hv]
  have r : a * q = a := by simp [ha, mul_assoc, i]
  rw [← h.constant (a := a) e i (by simp [ha, e, eu, ev]) l r]
  have x : v * C.d u = a + q * C.d q := by simpa [hu, eu, mul_add, ← mul_assoc, vu, ha] using congr(v * $(C.d_mul u q))
  have y : C.d v * u = C.d q - v * C.d u := by simp [← vu, C.d_mul, ev]
  have cancel {x y z : A} (h : x * y = z) (w) : w * x * y = w * z := by rw [mul_assoc, h]
  have w : C.d a = C.d v * C.d u * q - v * C.d u * C.d q := by simp [ha, C.d_mul, eu, ev, sub_eq_add_neg]
  have : C.curvature₂ (u * v) = u * (C.curvature₂ q + q * C.d a * q + a * a) * v := by
    rw [← curvature_mul_idempotent (by simp [eu, ev]) (by simp [← mul_assoc, cancel vu, hu])]
    simp [curvature₂, C.d_mul, eu, w, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, cancel vu, hu, cancel hv, x, cancel x, cancel y, cancel i, cancel l, cancel r, i, l, cancel (d_idem e i)]
    rw [show u * C.d q * a = 0 by rw [← l, ← mul_assoc, cancel (d_idem e i), mul_sub, ← mul_assoc, hu]; simp]; simp [add_comm]
  have left : q * (C.curvature₂ q + q * C.d a * q + a * a) = C.curvature₂ q + q * C.d a * q + a * a := by simp [curvature₂, mul_add, ← mul_assoc, i, l]
  generalize C.curvature₂ q + _ + _ = F at *
  have pow (k : ℕ) : (u * F * v) ^ (k + 1) = u * (F ^ (k + 1) * v) := by
    induction k with
    | zero => simp [mul_assoc]
    | succ k ih => rw [pow_succ, ih, pow_succ _ (k + 1)]; simp only [← mul_assoc, cancel vu, cancel left]
  rw [this, pow, h.even _ eu, mul_assoc, vu, ← h.even _ e, pow_succ', ← mul_assoc, left]

end Calculus
end Arakelov.Hodge
