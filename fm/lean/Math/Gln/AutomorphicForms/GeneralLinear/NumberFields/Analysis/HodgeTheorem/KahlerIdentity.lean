import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.ExteriorInnerProduct
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

namespace GeneralLinearForms.KahlerHodge.DifferentialAdjoint
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem second {L Λ H D : R} {N : ℕ} (hH : L * Λ - Λ * L = H) (h1 : H * Λ - Λ * H = -((2 : ℂ) • Λ)) (h2 : H * D - D * H = D) (h3 : L * D = D * L) (nil : Λ ^ N = 0) :
    Λ * (D * Λ - Λ * D) = (D * Λ - Λ * D) * Λ := by
  let A : Module.End ℂ R := LinearMap.mulLeft ℂ Λ - LinearMap.mulRight ℂ Λ
  have hA (u) : A u = Λ * u - u * Λ := rfl
  obtain ⟨m, hm⟩ : IsNilpotent A := Commute.isNilpotent_sub (LinearMap.commute_mulLeft_right Λ Λ) ⟨N, by rw [LinearMap.pow_mulLeft, nil]; simp⟩ ⟨N, by rw [LinearMap.pow_mulRight, nil]; simp⟩
  let v (k : ℕ) := (A ^ k) D
  have vs (k) : v (k + 1) = A (v k) := by simp only [v, pow_succ', Module.End.mul_apply]
  have jac (P u) : P * A u - A u * P = (P * Λ - Λ * P) * u - u * (P * Λ - Λ * P) + A (P * u - u * P) := by simp only [hA]; noncomm_ring
  have a (k : ℕ) : H * v k - v k * H = (1 - 2 * k : ℂ) • v k := by
    induction k with
    | zero => simpa [v] using h2
    | succ k ih =>
      rw [vs, jac, h1, ih, map_smul, hA]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      push_cast
      module
  have b (k : ℕ) : L * v (k + 1) - v (k + 1) * L = ((k + 1) * (1 - k) : ℂ) • v k := by
    induction k with
    | zero => rw [vs, jac, hH, a]; simp [v, h3]
    | succ k ih =>
      rw [vs, jac, hH, a, ih, map_smul, ← vs]
      push_cast
      module
  have c (k : ℕ) : v (k + 2) = 0 → v 2 = 0 := by
    induction k with
    | zero => exact id
    | succ k ih =>
      refine fun h => ih ?_
      have := b (k + 2)
      rw [h, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero] at this
      refine this.resolve_left (mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_)
      rw [sub_ne_zero]
      exact_mod_cast (by omega : 1 ≠ k + 2)
  have := c m (by simp only [v]; rw [add_comm, pow_add, hm, mul_zero]; rfl)
  rw [vs, vs, hA, hA] at this
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  simp only [v, pow_zero, Module.End.one_apply]
  noncomm_ring

theorem anti {Λ D e c δ : R} (hc : Λ * e - e * Λ = c) (hδ : D * Λ - Λ * D = δ) (h1 : D * e + e * D = 0) (h2 : Λ * c = c * Λ) (h3 : Λ * δ = δ * Λ) : δ * c + c * δ = 0 := by
  have : (δ * c + c * δ) + (δ * c + c * δ) = -(Λ * (Λ * (D * e + e * D) - (D * e + e * D) * Λ) - (Λ * (D * e + e * D) - (D * e + e * D) * Λ) * Λ)
      - ((Λ * δ - δ * Λ) * e + e * (Λ * δ - δ * Λ)) + (D * (Λ * c - c * Λ) + (Λ * c - c * Λ) * D) := by
    subst hc hδ; noncomm_ring
  rw [h1, h2, h3, ← two_smul ℂ] at this
  simpa [-smul_add] using this

theorem turn {s Λ D D' : R} {x y : ℂ} (r : x * x + y * y ≠ 0) (a : s * D = (x • D + y • D') * s) (b : s * D' = (x • D' - y • D) * s) (c : Λ * s = (x * x + y * y) • (s * Λ))
    (dd : D * D = 0) (dd' : D' * D' = 0) (an : D' * D = -(D * D')) : Commute s (D * (D' * Λ - Λ * D') + (D' * Λ - Λ * D') * D) := by
  replace a : SemiconjBy s D _ := a
  replace b : SemiconjBy s D' _ := b
  replace c : SemiconjBy s ((x * x + y * y) • Λ) Λ := by rw [SemiconjBy, c, mul_smul_comm]
  have e := (b.mul_right c).sub_right (c.mul_right b)
  have := ((a.mul_right e).add_right (e.mul_right a)).eq
  have d1 (u) : D * (D * u) = 0 := by rw [← mul_assoc, dd, zero_mul]
  have d2 (u) : D' * (D' * u) = 0 := by rw [← mul_assoc, dd', zero_mul]
  have d3 (u) : D' * (D * u) = -(D * (D' * u)) := by rw [← mul_assoc, an, neg_mul, mul_assoc]
  refine smul_right_injective R r (?_ : _ • _ = _ • _)
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, d1, d2, d3, an, mul_neg, neg_mul, zero_mul, mul_zero, smul_zero] at this ⊢
  linear_combination (norm := module) this

end GeneralLinearForms.KahlerHodge.DifferentialAdjoint
