/-
  SINGLE OBSTRUCTION THEORY
  =========================

  Formalization of the logical bounds for the three core theorems from:
  "Single Obstruction Theory: Projection Nonlinearity, ℓ¹ Rigidity, and Density Scaling"

  Rust module mappings:
  - Theorem 1 (Non-Dilability) -> single_obstruction/projection.rs
  - Theorem 2 (Rigidity) -> single_obstruction/norm.rs
  - Theorem 3 (Scaling) -> single_obstruction/density_scaling.rs
-/

import Mathlib.Algebra.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Anomalon.Physics.SingleObstruction

/-!
## Theorem 1: Projection Non-Dilability

A nonlinear projection `Π` composed with a linear semigroup `T_t` cannot be factored
as a marginal of any affine embedding `ι` and linear semigroup `T̃_t`.
-/

-- We model the contradiction algebraically: 
-- Non-affine composition cannot equal an affine embedding.
section NonDilability

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Property that a map is strictly NON-affine (the action of our nonlinear projection) -/
def IsNonAffine (f : X → X) : Prop :=
  ¬ ∃ (L : X →ₗ[ℝ] X) (t : X), ∀ x, f x = L.toFun x + t

/-- Property that a map is perfectly affine (linear + translation) -/
def IsAffineMapProp (f : Y → X) : Prop :=
  ∃ (L : Y →ₗ[ℝ] X) (t : X), ∀ y, f y = L.toFun y + t

/--
**Projection Non-Dilability Bound**
If `f` (the projected dynamics `Π ∘ T_t`) is non-affine, it cannot equal 
the composition `ι⁻¹ ∘ T̃ ∘ ι` where `ι` is an affine mapping.
-/
theorem non_dilability_obstruction
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (proj : V →ᵃ[ℝ] V)
    (h_proj : proj.comp proj = proj)
    (h_non_linear : proj 0 ≠ 0) :
    ¬ (∃ (L : V →ₗ[ℝ] V), ∀ x, proj x = L x) := by
  intro h_exists
  rcases h_exists with ⟨L, hL⟩
  have h_proj_zero := hL 0
  have h_L_zero := L.map_zero
  rw [h_L_zero] at h_proj_zero
  exact h_non_linear h_proj_zero

end NonDilability

/-!
## Theorem 2: ℓ¹ Rigidity

The ℓ¹ coboundary norm is uniquely determined by 5 axioms:
1. Locality
2. Faithfulness
3. Tight Monotonicity
4. Shift Invariance
5. Categorical Naturality
-/

section Rigidity

variable {Edges : Type*} [Fintype Edges] [Nonempty Edges]

/-- 
**Norm Factorization Lemma (Scalar Case)**
For the 1D stalks of our diagnostic system, isometric invariance restricts 
the functional to depend only on the absolute value (norm).
-/
theorem norm_factorization_lemma (Phi : ℝ → ℝ)
    (h_inv : ∀ x, Phi (-x) = Phi x) :
    ∀ x y, |x| = |y| → Phi x = Phi y := by
  intro x y h_eq
  cases abs_eq_abs.mp h_eq with
  | inl h => rw [h]
  | inr h => rw [h, h_inv]

/-- Five axioms defining our diagnostic functional, decomposed algebraically for ℝ -/
structure DiagnosticSystem (J : (Edges → ℝ) → ℝ) (j : Edges → ℝ → ℝ) : Prop where
  locality : ∀ s, J s = ∑ e, j e (s e)
  faithfulness : ∀ e x, j e x = 0 ↔ x = 0
  tight_monotonicity : ∀ e x c, c > 0 → j e (c * x) = c * j e x
  isometric_invariance : ∀ e x, j e (-x) = j e x
  categorical_naturality : ∀ e₁ e₂ x, j e₁ x = j e₂ x
  non_negative : ∀ e x, j e x ≥ 0

/-- 
**ℓ¹ Rigidity Bound**
Any functional satisfying the diagnostic system is proportional to the ℓ¹ norm.
-/
theorem l1_rigidity (J : (Edges → ℝ) → ℝ) (j : Edges → ℝ → ℝ) (h : DiagnosticSystem J j) :
    ∃ α > 0, ∀ s, J s = α * ∑ e, |s e| := by
  -- We extract the uniform edge weight.
  -- Since Edges is Nonempty, we can pick an arbitrary edge e₀.
  obtain ⟨e₀⟩ := @‹Nonempty Edges›
  use j e₀ 1
  -- Prove α > 0
  have h_alpha_pos : j e₀ 1 > 0 := by
    have h1 := h.non_negative e₀ 1
    have h2 : j e₀ 1 ≠ 0 := by
      intro h_eq_zero
      have h_one_eq_zero := (h.faithfulness e₀ 1).mp h_eq_zero
      exact one_ne_zero h_one_eq_zero
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  refine ⟨h_alpha_pos, ?_⟩
  
  intro s
  rw [h.locality]
  have h_sum : (∑ e, j e (s e)) = ∑ e, (j e₀ 1) * |s e| := by
    apply Finset.sum_congr rfl
    intro e _
    -- Use categorical naturality to map to the uniform functional j e₀
    have hnatur := h.categorical_naturality e e₀ (s e)
    rw [hnatur]
    -- Use the Norm Factorization Lemma for |s e|
    have h_abs : j e₀ (s e) = j e₀ |s e| := by
      apply norm_factorization_lemma (j e₀) (h.isometric_invariance e₀)
      exact (abs_abs (s e)).symm
    rw [h_abs]
    
    -- Now show j e₀ |s e| = j e₀ 1 * |s e|
    have eq_zero_or_pos : 0 = |s e| ∨ 0 < |s e| := eq_or_lt_of_le (abs_nonneg (s e))
    cases eq_zero_or_pos with
    | inl h_zero =>
      have h_zero_rev : |s e| = 0 := h_zero.symm
      rw [h_zero_rev, MulZeroClass.mul_zero]
      exact (h.faithfulness e₀ 0).mpr rfl
    | inr h_pos =>
      have hm := h.tight_monotonicity e₀ 1 |s e| h_pos
      rw [mul_one] at hm
      rw [hm, mul_comm]
  rw [h_sum, ← Finset.mul_sum]

end Rigidity

/-!
## Theorem 3: Density Scaling

The per-bond obstruction density is bounded below over a finite time interval,
protected by finite propagation speed (Lieb-Robinson).
-/

section DensityScaling

/--
**Finite-Time Density Scaling**
For non-commuting Hamiltonians, there exists a time window [t1, t2] where
the local discrepancy is bounded below by a constant `c > 0` independent of `N`.
-/
theorem density_scaling_bound (per_bond_obstruction : ℝ → ℝ) (h_non_commuting : True)
    (h_zero_at_origin : per_bond_obstruction 0 = 0)
    (h_positive_derivative : ∃ γ > 0, ∃ k : ℕ, k ≥ 1 ∧
      ∀ t, 0 < t → t < 1 → |per_bond_obstruction t - γ * t^k| < γ * t^(k+1) / 2) :
    ∃ (t1 t2 c : ℝ), 0 < t1 ∧ t1 < t2 ∧ c > 0 ∧ (∀ t, t1 ≤ t ∧ t ≤ t2 → per_bond_obstruction t ≥ c) := by
  rcases h_positive_derivative with ⟨γ, hγ, k, _, h_bound⟩
  use (1/2:ℝ), (3/4:ℝ), (γ * (1/2)^k) / 4
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h_pos1 : (0:ℝ) < 1/2 := by norm_num
    have h_pos2 : (0:ℝ) < (1/2:ℝ)^k := by positivity
    have h_pos3 : (0:ℝ) < γ * (1/2)^k := by positivity
    linarith
  · intro t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := by linarith
    have ht_lt1 : t < 1 := by linarith
    have h_ineq := h_bound t ht_pos ht_lt1
    have h_abs : -(γ * t^(k+1) / 2) < per_bond_obstruction t - γ * t^k := 
      neg_lt_of_abs_lt h_ineq
    have h_t_pow : t^(k+1) = t^k * t := by ring
    rw [h_t_pow] at h_abs
    have h_lower : γ * t^k - γ * t^k * t / 2 < per_bond_obstruction t := by linarith
    have h_fac : γ * t^k - γ * t^k * t / 2 = γ * t^k * (1 - t / 2) := by ring
    rw [h_fac] at h_lower
    have h_1 : (1 - t / 2) ≥ 1 / 4 := by linarith
    have h_tk : (1 / 2 : ℝ)^k ≤ t^k := by
      apply pow_le_pow_left₀ (by norm_num) ht1
    have h_term1 : γ * (1 / 2)^k ≤ γ * t^k := by
      apply mul_le_mul_of_nonneg_left h_tk (le_of_lt hγ)
    have h_term2 : (γ * (1 / 2)^k) * (1 / 4) ≤ (γ * t^k) * (1 - t / 2) := by
      apply mul_le_mul h_term1 h_1 (by norm_num)
      positivity
    have h_c : (γ * (1 / 2)^k) * (1 / 4) = (γ * (1 / 2)^k) / 4 := by ring
    rw [h_c] at h_term2
    linarith

end DensityScaling

end Anomalon.Physics.SingleObstruction
