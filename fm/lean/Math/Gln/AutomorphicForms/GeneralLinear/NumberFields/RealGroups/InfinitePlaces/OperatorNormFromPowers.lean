import Mathlib

open scoped InnerProductSpace

namespace GeneralLinearForms.Link.A.Power
variable {M H : Type} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {L : M →ₗ[ℂ] H} {W : Submodule ℂ M} {S : Module.End ℂ M}

theorem power_mem_aux (hS : ∀ v ∈ W, S v ∈ W) (r : ℕ) : ∀ v ∈ W, (S ^ r) v ∈ W := by
  induction r with
  | zero => exact fun v h => h
  | succ r ih => exact fun v h => by rw [pow_succ]; exact ih _ (hS v h)

theorem inner_pow_symm_of_inner_symm (hS : ∀ v ∈ W, S v ∈ W) (sym : ∀ v ∈ W, ∀ w ∈ W, ⟪L (S v), L w⟫_ℂ = ⟪L v, L (S w)⟫_ℂ) (r : ℕ) :
    ∀ v ∈ W, ∀ w ∈ W, ⟪L ((S ^ r) v), L w⟫_ℂ = ⟪L v, L ((S ^ r) w)⟫_ℂ := by
  induction r with
  | zero => exact fun v _ w _ => rfl
  | succ r ih =>
    intro v hv w hw
    conv_lhs => rw [pow_succ]
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih _ (hS v hv) w hw, sym v hv _ (power_mem_aux hS r w hw)]

theorem sq (hS : ∀ v ∈ W, S v ∈ W) (sym : ∀ v ∈ W, ∀ w ∈ W, ⟪L (S v), L w⟫_ℂ = ⟪L v, L (S w)⟫_ℂ) (r : ℕ) {v : M} (hv : v ∈ W) :
    ‖L ((S ^ r) v)‖ ^ 2 = ‖⟪L v, L ((S ^ (r * 2)) v)⟫_ℂ‖ := by
  rw [mul_two, pow_add, Module.End.mul_apply, ← inner_pow_symm_of_inner_symm hS sym r v hv _ (power_mem_aux hS r v hv), inner_self_eq_norm_sq_to_K]
  simp

theorem one (hS : ∀ v ∈ W, S v ∈ W) (sym : ∀ v ∈ W, ∀ w ∈ W, ⟪L (S v), L w⟫_ℂ = ⟪L v, L (S w)⟫_ℂ) {Λ A : ℝ} (hΛ : 0 < Λ) {v : M} (hv : v ∈ W)
    (h : ∀ r, 0 < r → ‖L ((S ^ r) v)‖ ≤ A * Λ ^ r) : ‖L (S v)‖ ≤ Λ * ‖L v‖ := by
  have st : ∀ r, ‖L ((S ^ r) v)‖ ^ 2 ≤ ‖L v‖ * ‖L ((S ^ (r * 2)) v)‖ := fun r => (sq hS sym r hv).trans_le (norm_inner_le_norm _ _)
  rcases (norm_nonneg (L v)).eq_or_lt with h0 | hN
  · have := st 1
    rw [← h0, zero_mul, pow_one] at this
    rw [← h0, mul_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (by positivity)) |>.le
  have ind : ∀ j : ℕ, ‖L (S v)‖ ^ 2 ^ j * ‖L v‖ ≤ ‖L ((S ^ 2 ^ j) v)‖ * ‖L v‖ ^ 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := pow_le_pow_left₀ (by positivity) ih 2
      have h2 := mul_le_mul_of_nonneg_right (st (2 ^ j)) (by positivity : 0 ≤ (‖L v‖ ^ 2 ^ j) ^ 2)
      rw [pow_succ 2 j, pow_mul ‖L (S v)‖, pow_mul ‖L v‖]
      refine le_of_mul_le_mul_right ?_ hN
      rw [mul_pow, mul_pow] at h1
      calc _ = (‖L (S v)‖ ^ 2 ^ j) ^ 2 * ‖L v‖ ^ 2 := by ring
        _ ≤ _ := h1.trans h2
        _ = _ := by ring
  by_contra hc
  have hq : 1 < ‖L (S v)‖ / (Λ * ‖L v‖) := (one_lt_div (by positivity)).2 (not_le.1 hc)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A / ‖L v‖) hq
  have h3 := hj.trans_le (pow_le_pow_right₀ hq.le (Nat.lt_two_pow_self (n := j)).le)
  rw [div_pow, div_lt_div_iff₀ hN (by positivity), mul_pow, ← mul_assoc] at h3
  exact absurd ((ind j).trans (mul_le_mul_of_nonneg_right (h _ (by positivity)) (by positivity))) (not_le.2 h3)

theorem power (hS : ∀ v ∈ W, S v ∈ W) (sym : ∀ v ∈ W, ∀ w ∈ W, ⟪L (S v), L w⟫_ℂ = ⟪L v, L (S w)⟫_ℂ) {Λ : ℝ} (hΛ : 0 < Λ) {D : Set M} (hD : D ⊆ W)
    (h : ∀ v ∈ D, ∃ A : ℝ, ∀ r, 0 < r → ‖⟪L v, L ((S ^ r) v)⟫_ℂ‖ ≤ A * Λ ^ r) {w : M} (hw : w ∈ W)
    (den : ∀ δ : ℝ, 0 < δ → ∃ v ∈ Submodule.span ℂ D, ‖L (w - v)‖ < δ) : ‖⟪L w, L (S w)⟫_ℂ‖ ≤ Λ * ‖L w‖ * ‖L w‖ := by
  have sp : ∀ v ∈ Submodule.span ℂ D, ∃ A : ℝ, ∀ r, 0 < r → ‖L ((S ^ r) v)‖ ≤ A * Λ ^ r := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨A, hA⟩ := h v hv
      refine ⟨√A, fun r hr => ?_⟩
      have h1 := (sq hS sym r (hD hv)).trans_le (hA (r * 2) (by positivity))
      refine (Real.le_sqrt_of_sq_le h1).trans_eq ?_
      rw [pow_mul, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    | zero => exact ⟨0, fun r _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨A, hA⟩ := hu
      obtain ⟨B, hB⟩ := hv
      exact ⟨A + B, fun r hr => by rw [map_add, map_add, add_mul]; exact norm_add_le_of_le (hA r hr) (hB r hr)⟩
    | smul c v _ hv =>
      obtain ⟨A, hA⟩ := hv
      exact ⟨‖c‖ * A, fun r hr => by rw [map_smul, map_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hA r hr) (norm_nonneg _)⟩
  have cl : IsClosed {u : H | ‖⟪u, L (S w)⟫_ℂ‖ ≤ Λ * ‖u‖ * ‖L w‖} := isClosed_le (by fun_prop) (by fun_prop)
  refine cl.closure_subset (a := L w) (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  obtain ⟨v, hv, hd⟩ := den δ hδ
  have hvW : v ∈ W := Submodule.span_le.2 hD hv
  obtain ⟨A, hA⟩ := sp v hv
  refine ⟨L v, ?_, by rwa [dist_eq_norm, ← map_sub]⟩
  show ‖⟪L v, L (S w)⟫_ℂ‖ ≤ _
  rw [← sym v hvW w hw]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (one hS sym hΛ hvW hA) (norm_nonneg _))

theorem adj {T T' : Module.End ℂ M} (hT : ∀ v ∈ W, T v ∈ W) (hT' : ∀ v ∈ W, T' v ∈ W) (ad : ∀ v ∈ W, ∀ w ∈ W, ⟪L w, L (T v)⟫_ℂ = ⟪L (T' w), L v⟫_ℂ) {Λ : ℝ} (hΛ : 0 < Λ)
    {D : Set M} (hD : D ⊆ W) (h : ∀ v ∈ D, ∃ A : ℝ, ∀ r, 0 < r → ‖⟪L v, L (((T' * T) ^ r) v)⟫_ℂ‖ ≤ A * (Λ ^ 2) ^ r) {w : M} (hw : w ∈ W)
    (den : ∀ δ : ℝ, 0 < δ → ∃ v ∈ Submodule.span ℂ D, ‖L (w - v)‖ < δ) : ‖L (T w)‖ ≤ Λ * ‖L w‖ := by
  have e : ∀ v ∈ W, ∀ w ∈ W, ⟪L v, L ((T' * T) w)⟫_ℂ = ⟪L (T v), L (T w)⟫_ℂ := fun v hv w hw => by
    rw [Module.End.mul_apply, ← inner_conj_symm, ← ad v hv _ (hT w hw), inner_conj_symm]
  have := power (S := T' * T) (fun v hv => hT' _ (hT v hv)) (fun v hv w hw => by rw [e v hv w hw, Module.End.mul_apply, ← ad w hw _ (hT v hv)]) (by positivity) hD h hw den
  rw [e w hw w hw, inner_self_eq_norm_sq_to_K] at this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (le_of_eq_of_le (by simp) (this.trans_eq (by ring)))

end GeneralLinearForms.Link.A.Power
