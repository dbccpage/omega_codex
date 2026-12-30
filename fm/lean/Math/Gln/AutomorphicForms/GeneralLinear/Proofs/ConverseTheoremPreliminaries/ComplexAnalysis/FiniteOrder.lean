import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FiniteOrderLemmas

open Complex Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteOrderEntire
open GeneralLinearForms.ConverseTheoremPreliminaries

lemma dG (c : ℂ) : Differentiable ℂ fun z : ℂ => (Gamma (z + c))⁻¹ := by
  have := differentiable_one_div_Gamma.comp (differentiable_id.add_const c)
  simpa [Function.comp_def] using this

lemma analyticOrderAt_inv_Gamma_eq_one (j : ℕ) : ∀ s c : ℂ, s + c = -(j : ℂ) → analyticOrderAt (fun z : ℂ => (Gamma (z + c))⁻¹) s = 1 := by
  induction j with
  | zero =>
    intro s c h
    have e : (fun z : ℂ => (Gamma (z + c))⁻¹) = (fun z : ℂ => z + c) * fun z : ℂ => (Gamma (z + (c + 1)))⁻¹ := by
      funext z; simp only [Pi.mul_apply]
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, add_assoc]
    have a1 : AnalyticAt ℂ (fun z : ℂ => z + c) s := (differentiable_id.add_const c).analyticAt s
    rw [e, analyticOrderAt_mul a1 ((dG (c + 1)).analyticAt s)]
    have o1 : analyticOrderAt (fun z : ℂ => z + c) s = 1 :=
      a1.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simpa using h) (by simp)
    have o2 : analyticOrderAt (fun z : ℂ => (Gamma (z + (c + 1)))⁻¹) s = 0 := by
      rw [((dG (c + 1)).analyticAt s).analyticOrderAt_eq_zero]
      have : s + (c + 1) = 1 := by rw [← add_assoc, h]; simp
      simp [this]
    rw [o1, o2, add_zero]
  | succ j ih =>
    intro s c h
    have e : (fun z : ℂ => (Gamma (z + c))⁻¹) = (fun z : ℂ => z + c) * fun z : ℂ => (Gamma (z + (c + 1)))⁻¹ := by
      funext z; simp only [Pi.mul_apply]
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, add_assoc]
    have a1 : AnalyticAt ℂ (fun z : ℂ => z + c) s := (differentiable_id.add_const c).analyticAt s
    rw [e, analyticOrderAt_mul a1 ((dG (c + 1)).analyticAt s)]
    have o1 : analyticOrderAt (fun z : ℂ => z + c) s = 0 := by
      rw [a1.analyticOrderAt_eq_zero, h]
      exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    rw [o1, zero_add]
    apply ih
    rw [← add_assoc, h]; push_cast; ring

lemma dC (p : ℂ) : Differentiable ℂ fun z : ℂ => (Gammaℂ (z + p))⁻¹ := by
  have := differentiable_Gammaℂ_inv.comp (differentiable_id.add_const p)
  simpa [Function.comp_def] using this

lemma analyticOrderAt_inv_complexGamma (s p : ℂ) : analyticOrderAt (fun z : ℂ => (Gammaℂ (z + p))⁻¹) s = if ∃ j : ℕ, s + p = -(j : ℂ) then 1 else 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have e : (fun z : ℂ => (Gammaℂ (z + p))⁻¹) = (fun z : ℂ => (2 * (2 * (Real.pi : ℂ)) ^ (-(z + p)))⁻¹) * fun z : ℂ => (Gamma (z + p))⁻¹ := by
      funext z; simp only [Pi.mul_apply, Gammaℂ_def, mul_inv]
    have hnz : ∀ z : ℂ, 2 * (2 * (Real.pi : ℂ)) ^ (-(z + p)) ≠ 0 := fun z =>
      mul_ne_zero two_ne_zero (by rw [cpow_def_of_ne_zero hpi]; exact exp_ne_zero _)
    have d1 : Differentiable ℂ (fun z : ℂ => (2 * (2 * (Real.pi : ℂ)) ^ (-(z + p)))⁻¹) := by
      apply Differentiable.inv _ hnz
      apply Differentiable.const_mul
      exact ((differentiable_id.add_const p).neg).const_cpow (Or.inl hpi)
    rw [e, analyticOrderAt_mul (d1.analyticAt s) ((dG p).analyticAt s), analyticOrderAt_inv_Gamma_eq_one j s p hj,
      ((d1.analyticAt s).analyticOrderAt_eq_zero).mpr (inv_ne_zero (hnz s)), zero_add]
  · rw [((dC p).analyticAt s).analyticOrderAt_eq_zero]
    apply inv_ne_zero
    rw [Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (by rw [cpow_def_of_ne_zero hpi]; exact exp_ne_zero _)) ?_
    exact Gamma_ne_zero fun m hm => h ⟨m, hm⟩

lemma rg_cons_eq_inv_GammaC_mul (p : ℂ) (μ : Multiset ℂ) : rg (p ::ₘ μ) = (fun z : ℂ => (Gammaℂ (z + p))⁻¹) * rg μ := by
  funext z; simp [rg]

lemma differentiable_rg (μ : Multiset ℂ) : Differentiable ℂ (rg μ) := by
  induction μ using Multiset.induction_on with
  | empty =>
    have : rg 0 = fun _ => (1 : ℂ) := by funext z; simp [rg]
    rw [this]; exact differentiable_const _
  | cons p μ ih => rw [rg_cons_eq_inv_GammaC_mul]; exact (dC p).mul ih

lemma analyticOrderAt_invGammaProduct (μ : Multiset ℂ) (s : ℂ) :
    analyticOrderAt (rg μ) s = (μ.filter fun p => ∃ j : ℕ, s + p = -(j : ℂ)).card := by
  induction μ using Multiset.induction_on with
  | empty =>
    have : rg 0 = fun _ => (1 : ℂ) := by funext z; simp [rg]
    rw [this, (analyticAt_const).analyticOrderAt_eq_zero.mpr one_ne_zero]; simp
  | cons p μ ih =>
    rw [rg_cons_eq_inv_GammaC_mul, analyticOrderAt_mul ((dC p).analyticAt s) ((differentiable_rg μ).analyticAt s), ih, analyticOrderAt_inv_complexGamma]
    by_cases h : ∃ j : ℕ, s + p = -(j : ℂ)
    · rw [if_pos h, Multiset.filter_cons_of_pos (p := fun p => ∃ j : ℕ, s + p = -(j : ℂ)) _ h, Multiset.card_cons]; push_cast; rw [add_comm]
    · rw [if_neg h, Multiset.filter_cons_of_neg (p := fun p => ∃ j : ℕ, s + p = -(j : ℂ)) _ h, zero_add]

theorem main : FiniteOrderInStripsRules :=
  ⟨finiteOrder_mul, finiteOrder_comp_add_const, finiteOrder_const, fun μ => ⟨differentiable_rg μ, analyticOrderAt_invGammaProduct μ⟩, cancel⟩

end GeneralLinearForms.Proofs₂.FiniteOrderEntire
