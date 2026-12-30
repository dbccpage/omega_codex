import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres

open Complex

namespace GeneralLinearForms.Proofs₂.PoleOrderComparison

theorem main : GeneralLinearForms.ProductsFromTransfers.PoleComparisonOfProducts := by
  intro A B _ _ H u p H' u' p' x hH hH1 hH' hx heq ⟨i0, hp0, hu0⟩
  by_contra hcon
  push Not at hcon
  set U : Set ℂ := {s | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  let f : ℂ → ℂ := fun s => (∏ i, H i s) * ∏ j, (s - x j - 1 - u' j * I) ^ p' j
  let g : ℂ → ℂ := fun s => (∏ j, H' j (s - x j)) * ∏ i, (s - 1 - u i * I) ^ p i
  have hf : DifferentiableOn ℂ f U := by
    apply DifferentiableOn.mul
    · refine DifferentiableOn.fun_finsetProd (fun i _ => (hH i).mono ?_)
      intro s hs
      have : (1 / 2 : ℝ) < s.re := hs
      show 0 < s.re
      linarith
    · apply Differentiable.differentiableOn
      fun_prop
  have hg : DifferentiableOn ℂ g U := by
    apply DifferentiableOn.mul
    · refine DifferentiableOn.fun_finsetProd (fun j _ => ?_)
      refine (hH' j).comp (f := fun s : ℂ => s - x j) (by fun_prop) ?_
      intro s hs
      have h1 : (1 / 2 : ℝ) < s.re := hs
      have h2 := (abs_lt.1 (hx j)).2
      show 0 < (s - x j).re
      simp
      linarith
    · apply Differentiable.differentiableOn
      fun_prop
  have hne : ∀ (s : ℂ) (y : ℝ), 3 < s.re → s - 1 - y * I ≠ 0 := by
    intro s y hs h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hne' : ∀ (s : ℂ) (j : B), 3 < s.re → s - x j - 1 - u' j * I ≠ 0 := by
    intro s j hs h0
    have := congrArg Complex.re h0
    have h2 := (abs_lt.1 (hx j)).2
    simp at this
    linarith
  have hfg : ∀ s : ℂ, 3 < s.re → f s = g s := by
    intro s hs
    have h := heq s hs
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_div_iff
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne s _ hs))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hne' s j hs))] at h
    exact h
  have h4 : (4 : ℂ) ∈ U := by simp [hU]; norm_num
  have hev : f =ᶠ[nhds (4 : ℂ)] g := by
    have : {s : ℂ | 3 < s.re} ∈ nhds (4 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    exact Filter.mem_of_superset this (fun s hs => hfg s hs)
  have hE := (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hUo) hUc h4 hev
  have h1 : f 1 = g 1 := hE (by simp [hU]; norm_num)
  have hg1 : g 1 = 0 := by
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    simp [hu0, hp0]
  have hf1 : f 1 ≠ 0 := by
    apply mul_ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun i _ => hH1 i
    · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      by_cases hp : p' j = 0
      · simp [hp]
      · apply pow_ne_zero
        intro h0
        have hr := congrArg Complex.re h0
        have hi := congrArg Complex.im h0
        simp at hr hi
        exact hcon j hp hi hr
  exact hf1 (h1.trans hg1)

end GeneralLinearForms.Proofs₂.PoleOrderComparison
