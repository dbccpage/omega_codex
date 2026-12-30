import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {E M : Type*} [Group E] [AddCommGroup M] [DistribMulAction E M] {V P : Subgroup E}
  [hP : P.Normal] (h₀ : ∀ a : M, (∀ x ∈ P, x • a = a) → a = 0)

include h₀

theorem oneCocycle_of_restriction {u : E → M} (hu : ∀ e e', u (e * e') = u e + e • u e') {b : M}
    (hb : ∀ x ∈ P, u x + b = x • b) (e : E) : u e + b = e • b := by
  refine sub_eq_zero.1 (h₀ _ fun x hx => ?_)
  have h₁ := congr(e • $(hb _ (hP.conj_mem' x hx e)))
  have h₂ := hu e (e⁻¹ * x * e)
  simp only [smul_add, smul_sub, smul_smul, mul_assoc, mul_inv_cancel_left] at h₁ h₂ ⊢
  linear_combination (norm := abel) h₁ + h₂ - hu x e - hb x hx

theorem twoCocycle_of_restriction [hV : V.Normal]
    (h₁ : ∀ u : E → M, (∀ x ∈ P, ∀ y ∈ P, u (x * y) = u x + x • u y) → (∀ v ∈ V, u v = 0) →
      ∃ b, ∀ x ∈ P, u x + b = x • b)
    {c : E → E → M} (hc : ∀ e e' e'', c e e' + c (e * e') e'' = e • c e' e'' + c e (e' * e''))
    (hcV : ∀ v ∈ V, ∀ e, c v e = 0 ∧ c e v = 0) {b : E → M}
    (hb : ∀ x ∈ P, ∀ y ∈ P, b x + x • b y + c x y = b (x * y))
    (hbV : ∀ e, ∀ v ∈ V, b (e * v * e⁻¹) = e • b v) :
    ∃ B : E → M, (∀ e e', B e + e • B e' + c e e' = B (e * e')) ∧ ∀ x ∈ P, B x = b x := by
  let N (e : E) (a : M) : Prop :=
    ∀ x ∈ P, e • b (e⁻¹ * x * e) + c e (e⁻¹ * x * e) - b x - c x e + a = x • a
  have unique {e a a'} (h : N e a) (h' : N e a') : a = a' :=
    sub_eq_zero.1 <| h₀ _ fun x hx => by rw [smul_sub, ← h x hx, ← h' x hx, add_sub_add_left_eq_sub]
  have key (e : E) : ∃ a, N e a := by
    refine h₁ _ (fun x hx y hy => ?_) fun v hv => ?_
    · have k₁ := congr(e • $(hb _ (hP.conj_mem' x hx e) _ (hP.conj_mem' y hy e)))
      have k₂ := hc e (e⁻¹ * x * e) (e⁻¹ * y * e)
      have k₃ := hc x e (e⁻¹ * y * e)
      simp only [smul_add, smul_sub, smul_smul, mul_assoc, mul_inv_cancel_left] at k₁ k₂ k₃ ⊢
      linear_combination (norm := abel) -k₁ - k₂ + k₃ - hc x y e + hb x hx y hy
    · have hv' := hV.conj_mem' v hv e
      rw [← hbV e _ hv', (hcV _ hv' e).2, (hcV v hv e).1]
      simp [mul_assoc]
  choose B hB using key
  refine ⟨B, fun e e' => unique (fun x hx => ?_) (hB _), fun e he => unique (hB _) fun x hx => ?_⟩
  · have k₀ := hB e x hx
    have k₁ := congr(e • $(hB e' _ (hP.conj_mem' x hx e)))
    have k₂ := hc e e' ((e * e')⁻¹ * x * (e * e'))
    have k₃ := hc e (e⁻¹ * x * e) e'
    simp only [smul_add, smul_sub, smul_smul, mul_assoc, mul_inv_rev, mul_inv_cancel_left]
      at k₀ k₁ k₂ k₃ ⊢
    linear_combination (norm := abel) k₀ + k₁ + k₂ - k₃ + hc x e e'
  · have k := hb e he _ (hP.conj_mem' x hx e)
    simp only [mul_assoc, mul_inv_cancel_left] at k ⊢
    linear_combination (norm := abel) k - hb x hx e he

end MainClauses.AnabelianReciprocity.Tower.Action
