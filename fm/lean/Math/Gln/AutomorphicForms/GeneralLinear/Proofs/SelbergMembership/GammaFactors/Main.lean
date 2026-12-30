import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.GammaFactors.Reduction

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_gam
open GeneralLinearForms.SelbergMembership GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions

def E (L : Multiset CharacterEntry) (s : ℂ) : ℂ := exp ((L.map fun x => (s + x.2) ^ 2).sum)
def U (L : Multiset CharacterEntry) : ℂ := (L.map fun x => I ^ (-(wt ℝ x.1 : ℤ))).prod
def AA (L : Multiset CharacterEntry) : Multiset ℂ := L.map fun x => x.2 + wt ℝ x.1
def ConjugateShiftMultiset (L : Multiset CharacterEntry) : Multiset ℂ := L.map fun x => wt ℝ x.1 - conj x.2

lemma dd1 : dd ℝ = 1 := by simp [dd]
lemma wt_neg (i : ℤ) : wt ℝ (-i) = wt ℝ i := by simp only [wt, dd1, if_true]; congr 1; omega

lemma E_cons (x : CharacterEntry) (L : Multiset CharacterEntry) (s : ℂ) : E (x ::ₘ L) s = exp ((s + x.2) ^ 2) * E L s := by simp [E, exp_add]

lemma EL_real_eq_mul_invGammaProd (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft ℝ L s = E L s * ig (AA L) s := by
  induction L using Multiset.induction_on with
  | empty => simp [GaussianGammaProductLeft, E, AA, ig]
  | cons x L ih =>
    have : AA (x ::ₘ L) = (x.2 + wt ℝ x.1) ::ₘ AA L := by simp [AA]
    rw [this, invGammaProd_cons, E_cons, mul_mul_mul_comm, ← ih]
    simp [GaussianGammaProductLeft, iL, dd1, g, add_assoc]

lemma ER_real_eq_mul (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight ℝ L s = U L * (E L s * cg (ConjugateShiftMultiset L) s) := by
  induction L using Multiset.induction_on with
  | empty => simp [GaussianGammaProductRight, E, ConjugateShiftMultiset, cg, ig, U]
  | cons x L ih =>
    have h1 : ConjugateShiftMultiset (x ::ₘ L) = (wt ℝ x.1 - conj x.2) ::ₘ ConjugateShiftMultiset L := by simp [ConjugateShiftMultiset]
    have h2 : U (x ::ₘ L) = I ^ (-(wt ℝ x.1 : ℤ)) * U L := by simp only [U, Multiset.map_cons, Multiset.prod_cons]
    have h3 : GaussianGammaProductRight ℝ (x ::ₘ L) s = exp ((s + x.2) ^ 2) * (I ^ (-(wt ℝ x.1 : ℤ)) * g (1 - s + conj (wt ℝ x.1 - conj x.2))) * GaussianGammaProductRight ℝ L s := by
      simp only [GaussianGammaProductRight, Multiset.map_cons, Multiset.prod_cons, iR, iL, dd1, if_true, wt_neg, g, map_sub, conj_conj, map_natCast]
      congr 5; ring
    rw [h1, h2, h3, cg_cons, E_cons, ih]; ring

lemma U_norm (L : Multiset CharacterEntry) : ‖U L‖ = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [U]
  | cons x L ih =>
    have h2 : U (x ::ₘ L) = I ^ (-(wt ℝ x.1 : ℤ)) * U L := by simp only [U, Multiset.map_cons, Multiset.prod_cons]
    rw [h2, norm_mul, ih]; simp

lemma E_diff (L : Multiset CharacterEntry) : Differentiable ℂ (E L) := by
  induction L using Multiset.induction_on with
  | empty => unfold E; simp
  | cons x L ih =>
    have : E (x ::ₘ L) = fun s => exp ((s + x.2) ^ 2) * E L s := funext (E_cons x L)
    rw [this]; fun_prop

lemma ord_unit {e f : ℂ → ℂ} (he : Differentiable ℂ e) (hf : Differentiable ℂ f) (h0 : ∀ s, e s ≠ 0) (s : ℂ) :
    analyticOrderAt (fun z => e z * f z) s = analyticOrderAt f s := by
  have := analyticOrderAt_mul (he.analyticAt s) (hf.analyticAt s)
  rw [(he.analyticAt s).analyticOrderAt_eq_zero.2 (h0 s), zero_add] at this
  exact this

lemma line_id {f p : ℂ → ℂ} (hf : Differentiable ℂ f) (hp : Differentiable ℂ p) (h : ∀ s : ℂ, s.re = 1 / 2 → f s = p s) : f = p := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := 1 / 2) (fun z _ => hf.analyticAt z) (fun z _ => hp.analyticAt z)
  have t : Tendsto (fun t : ℝ => (1 / 2 + t * I : ℂ)) (𝓝[≠] 0) (𝓝[≠] (1 / 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Continuous fun t : ℝ => (1 / 2 + t * I : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  exact t.frequently (Eventually.frequently (Eventually.of_forall fun t => h _ (by simp)))

lemma sym (A C : Multiset ℂ) (κ b : ℝ) (hκ : 0 < κ) (h : ∀ s : ℂ, s.re = 1 / 2 → ‖cg C s‖ = κ * Real.exp (b * s.im) * ‖ig A s‖) (s : ℂ) :
    n A s + n A (1 - conj s) = n C s + n C (1 - conj s) := by
  have e : ig C * cg C = fun s => ((κ : ℂ) ^ 2 * exp (-2 * b * I * (s - 1 / 2))) * (ig A * cg A) s := by
    apply line_id ((differentiable_invGammaProd C).mul (cg_diff C))
    · exact Differentiable.mul (by fun_prop) ((differentiable_invGammaProd A).mul (cg_diff A))
    · intro s hs
      have σ : 1 - conj s = s := by apply Complex.ext <;> simp [hs]; norm_num
      have h1 := h s hs
      have h2 : -2 * b * I * (s - 1 / 2) = ((b * s.im : ℝ) : ℂ) * 2 := by
        apply Complex.ext <;> simp [hs]; ring
      simp only [Pi.mul_apply, cg, σ, mul_conj', norm_conj] at h1 ⊢
      rw [h1, h2, show ((b * s.im : ℝ) : ℂ) * 2 = (b * s.im : ℝ) + (b * s.im : ℝ) by ring, exp_add, ← ofReal_exp]
      push_cast; ring
  have o : analyticOrderAt (ig C * cg C) s = analyticOrderAt _ s := congrArg (fun f => analyticOrderAt f s) e
  rw [ord_unit (by fun_prop) ((differentiable_invGammaProd A).mul (cg_diff A)) (fun s => mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 hκ.ne')) (exp_ne_zero _)),
    analyticOrderAt_mul ((differentiable_invGammaProd C).analyticAt s) ((cg_diff C).analyticAt s),
    analyticOrderAt_mul ((differentiable_invGammaProd A).analyticAt s) ((cg_diff A).analyticAt s), analyticOrderAt_invGammaProd, analyticOrderAt_invGammaProd, ord_cg, ord_cg] at o
  exact_mod_cast o.symm

theorem main : SelbergMembership.St_gam := by
  intro L κ b hκ hz hn ho
  have U0 : U L ≠ 0 := norm_ne_zero_iff.1 (by rw [U_norm]; exact one_ne_zero)
  have E0 : ∀ s, E L s ≠ 0 := fun s => exp_ne_zero _
  have S := sym (AA L) (ConjugateShiftMultiset L) κ b hκ fun s hs => by
    have := hn s hs
    rw [EL_real_eq_mul_invGammaProd, ER_real_eq_mul, norm_mul, norm_mul, norm_mul, U_norm] at this
    apply mul_left_cancel₀ (norm_ne_zero_iff.2 (E0 s))
    linear_combination this
  obtain ⟨μ, c, h1, h2, h3, h4⟩ := core _ (AA L) (ConjugateShiftMultiset L) (Nat.lt_succ_self _) S fun s hs => by
    by_cases h1 : 1 ≤ s.re
    · have := ho s h1
      rw [funext (EL_real_eq_mul_invGammaProd L), funext (ER_real_eq_mul L), ord_unit (E_diff L) (differentiable_invGammaProd _) E0,
        ord_unit (f := fun z => E L z * cg (ConjugateShiftMultiset L) z) (differentiable_const _) ((E_diff L).mul (cg_diff _)) (fun _ => U0), ord_unit (E_diff L) (cg_diff _) E0, analyticOrderAt_invGammaProd, ord_cg] at this
      exact_mod_cast this
    · by_cases h2 : s.re = 1 / 2
      · have σ : 1 - conj s = s := by apply Complex.ext <;> simp [h2]; norm_num
        have := S s
        rw [σ] at this ⊢; omega
      · have : n (AA L) s = 0 := by
          apply Multiset.sum_eq_zero
          intro y hy
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
          refine if_neg fun h0 => h2 ?_
          obtain ⟨j, hj⟩ := Gammaℝ_eq_zero_iff.1 h0
          obtain ⟨m, hm⟩ := hz x hx
          have := congrArg re hj
          simp at this
          have e : 2 * s.re = ((-4 * j - m - 2 * wt ℝ x.1 : ℤ) : ℝ) := by push_cast; linarith
          generalize (-4 * j - m - 2 * wt ℝ x.1 : ℤ) = r at e
          have r0 : (0 : ℝ) < r := by linarith
          have r2 : (r : ℝ) < 2 := by linarith
          have : r = 1 := by
            have : 0 < r := by exact_mod_cast r0
            have : r < 2 := by exact_mod_cast r2
            omega
          rw [this] at e; push_cast at e; linarith
        omega
  refine ⟨μ, U L * c, by simpa [AA] using h1, h2, mul_ne_zero U0 h3, fun s => ?_⟩
  rw [EL_real_eq_mul_invGammaProd, ER_real_eq_mul]
  have := h4 s
  unfold cg at this ⊢
  linear_combination U L * E L s * this

end GeneralLinearForms.Proofs₂.SelbergMembership_gam
