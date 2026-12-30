import Mathlib
set_option autoImplicit false
namespace AndrePinkZannierTheory.P.DegreeScalingLemmas
open MvPolynomial
variable {ι : Type} {P : MvPolynomial ι ℂ} {e : ℕ}

theorem sm [Fintype ι] (h : P.IsHomogeneous e) {c : ℂ} (c0 : c ≠ 0) (x : ι → ℂ) : eval (c • x) P = 0 ↔ eval x P = 0 := by
  have h0 : eval (c • x) P = c ^ e * eval x P := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : ∑ i, d i = e := by
      rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
    ring
  rw [h0, mul_eq_zero, or_iff_right (pow_ne_zero e c0)]

theorem scale (h : P.IsHomogeneous e) (P0 : P ≠ 0) {a : ι → ℂ} (a0 : ∀ i, a i ≠ 0) :
    ∃ Q : MvPolynomial ι ℂ, Q ≠ 0 ∧ Q.IsHomogeneous e ∧ ∀ x : ι → ℂ, eval (fun i => x i * a i) Q = eval x P := by
  have h1 : ∀ x : ι → ℂ, eval (fun i => x i * a i) (eval₂ C (fun i => C (a i)⁻¹ * X i) P) = eval x P := fun x => by
    rw [← eval_assoc]
    refine congrArg (eval · P) (_root_.funext fun i => ?_)
    rw [Function.comp_apply, map_mul, eval_C, eval_X, mul_comm, mul_inv_cancel_right₀ (a0 i)]
  refine ⟨_, fun o => P0 (MvPolynomial.funext fun x => by rw [← h1, o, map_zero, map_zero]), ?_, h1⟩
  have h2 := h.eval₂ C (fun i => C (a i)⁻¹ * X i) (fun r => isHomogeneous_C _ r) fun i => (isHomogeneous_X ℂ i).C_mul _
  rwa [one_mul] at h2

theorem glue {α β γ δ : Type} (ε : α ⊕ β ≃ γ) (c : α → δ) (d : β → δ) : ∃ f : γ → δ, f ∘ ε ∘ Sum.inl = c ∧ f ∘ ε ∘ Sum.inr = d :=
  ⟨Sum.elim c d ∘ ε.symm, _root_.funext fun _ => by simp, _root_.funext fun _ => by simp⟩

end AndrePinkZannierTheory.P.DegreeScalingLemmas
