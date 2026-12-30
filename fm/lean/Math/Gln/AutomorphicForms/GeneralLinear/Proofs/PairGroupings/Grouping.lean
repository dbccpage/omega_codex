import Gln.AutomorphicForms.GeneralLinear.Proofs.PairGroupings.ProductHolomorphy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings

theorem main : NumberFieldPlaces.St_q1 → St_grp := by
  intro hq1 k _ _ S m m' H u e σ₀ hC hE
  have hq : ∀ v : Pl k, 0 < q v := fun v => by linarith [(hq1 k).1 v]
  set U : Set ℂ := {s | σ₀ < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt σ₀).isPreconnected
  have hdH : ∀ x ∈ m + m', DifferentiableOn ℂ (fun s => H x (s - x.1)) U := by
    intro x hx
    obtain ⟨hc, hx1⟩ := hC x hx
    refine hc.2.1.comp (f := fun s : ℂ => s - x.1) (by fun_prop) ?_
    intro s hs
    have : σ₀ < s.re := hs
    simp
    linarith
  have hdD : ∀ x : ℝ × Sys k × Sys k, DifferentiableOn ℂ (fun s : ℂ => (s - x.1 - 1 - u x * I) ^ e x) U := by
    intro x
    fun_prop
  have hl : ∀ x ∈ m, x ∈ m + m' := fun x hx => Multiset.mem_add.2 (Or.inl hx)
  have hr : ∀ x ∈ m', x ∈ m + m' := fun x hx => Multiset.mem_add.2 (Or.inr hx)
  have hF : DifferentiableOn ℂ (fun s => (m.map fun x => H x (s - x.1)).prod * (m'.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod) U :=
    (dprod U (fun x s => H x (s - x.1)) m fun x hx => hdH x (hl x hx)).mul (dprod U (fun x s => (s - x.1 - 1 - u x * I) ^ e x) m' fun x _ => hdD x)
  have hG : DifferentiableOn ℂ (fun s => (m'.map fun x => H x (s - x.1)).prod * (m.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod) U :=
    (dprod U (fun x s => H x (s - x.1)) m' fun x hx => hdH x (hr x hx)).mul (dprod U (fun x s => (s - x.1 - 1 - u x * I) ^ e x) m fun x _ => hdD x)
  have hfar : ∀ s : ℂ, σ₀ + 2 < s.re → (m.map fun x => H x (s - x.1)).prod * (m'.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod =
      (m'.map fun x => H x (s - x.1)).prod * (m.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod := by
    intro s hs
    have h1 := far hq S H u e s m fun x hx => ⟨(hC x (hl x hx)).1, by linarith [(hC x (hl x hx)).2]⟩
    have h2 := far hq S H u e s m' fun x hx => ⟨(hC x (hr x hx)).1, by linarith [(hC x (hr x hx)).2]⟩
    have hf : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (tot m v) (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (eulerFactorPolynomial (tot m' v) (qs v.1 s))⁻¹ := by
      funext v
      rw [hE v.1 v.2]
    rw [hf] at h1
    have h3 := h1.unique h2
    rw [Multiset.prod_map_div, Multiset.prod_map_div] at h3
    have hne : ∀ n : Multiset (ℝ × Sys k × Sys k), (∀ x ∈ n, x ∈ m + m') → (n.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod ≠ 0 := by
      intro n hn h0
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
      have h4 := congrArg Complex.re (eq_zero_of_pow_eq_zero hx0)
      simp at h4
      linarith [(hC x (hn x hx)).2]
    exact (div_eq_div_iff (hne m hl) (hne m' hr)).1 h3
  intro s hs
  have hz : ((σ₀ + 3 : ℝ) : ℂ) ∈ U := by simp [hU]
  refine (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hUo) hUc hz ?_ hs
  have hV : {s : ℂ | σ₀ + 2 < s.re} ∈ nhds ((σ₀ + 3 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  exact Filter.mem_of_superset hV fun s hs => hfar s hs

end GeneralLinearForms.Proofs₂.PairGroupingEulerProduct
