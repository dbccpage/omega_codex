import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.StepStatements

open Complex
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Link.Y
open GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.SelbergMembership_gam

theorem n_rec (A : Multiset ℂ) {s s' t : ℂ} {h : ℂ → ℂ} (e : s' = s + 2) (H : ∀ a, s + a = 0 ↔ t = h a) : n A s = n A s' + (A.map h).count t := by
  induction A using Multiset.induction_on with
  | empty => simp [n]
  | cons a A ih =>
    rw [n_cons, n_cons, ih, dl_eq_dl_add_two_add_ite, Multiset.map_cons, Multiset.count_cons, e, add_right_comm s 2, if_congr (H a) rfl rfl]
    omega

theorem s_rat : St_rat := fun L μ c hc _ h => by
  have o : ∀ s, n (ConjugateShiftMultiset L) (1 - conj s) + n μ s = n (AA L) s + n μ (1 - conj s) := fun s => by
    have e : (fun z => U L * (cg (ConjugateShiftMultiset L) * ig μ) z) = fun z => c * (ig (AA L) * cg μ) z := funext fun z => mul_left_cancel₀ (a := E L z) (exp_ne_zero _) (by
      have := h z
      rw [EL_real_eq_mul_invGammaProd, ER_real_eq_mul, ← cg] at this
      simp only [Pi.mul_apply]
      linear_combination this)
    have := congrArg (analyticOrderAt · s) e
    rw [ord_unit (differentiable_const _) ((cg_diff _).mul (differentiable_invGammaProd _)) fun _ => norm_ne_zero_iff.1 (U_norm L ▸ one_ne_zero),
      ord_unit (differentiable_const _) ((differentiable_invGammaProd _).mul (cg_diff _)) fun _ => hc, analyticOrderAt_mul ((cg_diff _).analyticAt s) ((differentiable_invGammaProd _).analyticAt s),
      analyticOrderAt_mul ((differentiable_invGammaProd _).analyticAt s) ((cg_diff _).analyticAt s), analyticOrderAt_invGammaProd, analyticOrderAt_invGammaProd, ord_cg, ord_cg] at this
    exact_mod_cast this
  have e : (L.map Prod.snd).map (1 - ·) + (L.map Prod.snd).map (2 - ·) = (AA L).map (2 - ·) + (ConjugateShiftMultiset L).map fun w => 1 + conj w := by
    have b : ∀ f g : CharacterEntry → ℂ, L.map f + L.map g = L.bind fun x => {f x} + {g x} := fun f g => by simp only [Multiset.bind_add, Multiset.bind_singleton]
    simp only [AA, ConjugateShiftMultiset, Multiset.map_map, b]
    refine Multiset.bind_congr fun x _ => ?_
    obtain w | w : wt ℝ x.1 = 0 ∨ wt ℝ x.1 = 1 := by simp only [wt, dd1, ite_true]; omega
    · rw [add_comm]; simp [w, sub_eq_add_neg]
    · congr 2 <;> simp [w] <;> ring
  refine e.trans (Multiset.ext.2 fun t => ?_)
  have p := fun A => n_rec A (s := t - 2) (s' := t) (t := t) (h := (2 - ·)) (by ring) fun a => ⟨fun x => by linear_combination x, fun x => by linear_combination x⟩
  have r := fun A => n_rec A (s := 1 - conj t) (s' := 1 - conj (t - 2)) (t := t) (h := fun w => 1 + conj w) (by simp [map_ofNat]; ring) fun a =>
    ⟨fun x => by have := congrArg conj x; simp at this; linear_combination -this, fun x => by simp [x]⟩
  have := o (t - 2)
  have := o t
  have := p μ
  have := p (AA L)
  have := r μ
  have := r (ConjugateShiftMultiset L)
  simp only [Multiset.count_add]
  omega

end GeneralLinearForms.Link.Y
