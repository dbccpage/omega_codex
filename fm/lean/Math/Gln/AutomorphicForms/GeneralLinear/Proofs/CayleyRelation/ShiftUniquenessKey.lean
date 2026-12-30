import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Filter Complex Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyShiftUniquenessKey
open GeneralLinearForms.CayleyRelation

def PP (m : Multiset ℂ) (s : ℂ) : ℂ := (m.map fun z => (s - 1 + z) * (s - 2 + z)).prod

theorem differentiable_PP (m : Multiset ℂ) : Differentiable ℂ (PP m) := by
  induction m using Multiset.induction_on with
  | empty =>
    have : PP 0 = fun _ => 1 := by funext s; simp [PP]
    rw [this]; exact differentiable_const _
  | cons a m ih =>
    have : PP (a ::ₘ m) = fun s => ((s - 1 + a) * (s - 2 + a)) * PP m s := by
      funext s; simp [PP]
    rw [this]
    exact (((differentiable_id.sub_const 1).add_const a).mul ((differentiable_id.sub_const 2).add_const a)).mul ih

theorem PP_eq_prod_sub (m : Multiset ℂ) (s : ℂ) : PP m s = ((m.map (1 - ·) + m.map (2 - ·)).map fun z => s - z).prod := by
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map, PP, Multiset.prod_map_mul]
  congr 1
  · congr 1; apply Multiset.map_congr rfl; intro z _; simp only [Function.comp]; ring
  · congr 1; apply Multiset.map_congr rfl; intro z _; simp only [Function.comp]; ring

theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (a : ℝ) (h : ∀ s : ℂ, a < s.re → f s = g s) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  refine hfa.eq_of_eventuallyEq hga (z₀ := ((a + 1 : ℝ) : ℂ)) ?_
  have ho : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds (show a < (((a + 1 : ℝ) : ℂ)).re by simp)] with s hs using h s hs

theorem identity_theorem_one_sub_halfPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (a : ℝ) (h : ∀ s : ℂ, a < s.re → f (1 - s) = g (1 - s)) : f = g := by
  have h1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have := idt (hf.comp h1) (hg.comp h1) a h
  funext s
  have h2 := congrFun this (1 - s)
  simpa using h2

theorem mul_ne_zero_of_differentiable {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {a b : ℂ} (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ s, f s ≠ 0 ∧ g s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have h0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun z _ => analyticAt_const
  have : g = fun _ => 0 := by
    refine hga.eq_of_eventuallyEq h0 (z₀ := a) ?_
    filter_upwards [hf.continuous.continuousAt.eventually_ne ha] with s hs using hc s hs
  exact hb (congrFun this b)

theorem main : ProportionalPolynomialsSameRoots → ReflectedShiftsDetermineMultiset → St_key1 := by
  intro polarization_condition hm12 H H' m m' σ₁ hH
  rintro ⟨U, V, C, σ₀, hU, hV, hC, ⟨s₁, hV1⟩, hR, hL⟩ ⟨U', V', C', σ₀', hU', hV', hC', ⟨s₂, hV2⟩, hR', hL'⟩
  change ∀ s : ℂ, σ₀ < s.re → U s * H (s - 2) = PP m s * H s * V s at hR
  change ∀ s : ℂ, σ₀' < s.re → U' s * H (s - 2) = PP m' s * H s * V' s at hR'
  have dP := differentiable_PP m
  have dP' := differentiable_PP m'
  set a : ℝ := max (max σ₀ σ₀') σ₁ + 2 with ha
  have a0 : ∀ s : ℂ, a < s.re → σ₀ < s.re ∧ σ₀' < s.re ∧ σ₁ < s.re ∧ σ₁ < (s - 2).re ∧ σ₁ < (s + 2).re := by
    intro s hs
    have h1 := le_max_left (max σ₀ σ₀') σ₁
    have h2 := le_max_right (max σ₀ σ₀') σ₁
    have h3 := le_max_left σ₀ σ₀'
    have h4 := le_max_right σ₀ σ₀'
    simp only [Complex.sub_re, Complex.add_re]
    norm_num
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have Pne : ∀ μ : Multiset ℂ, ∃ s, PP μ s ≠ 0 := by
    intro μ
    by_contra hc
    push Not at hc
    have := polarization_condition (μ.map (1 - ·) + μ.map (2 - ·)) (0 ::ₘ (μ.map (1 - ·) + μ.map (2 - ·))) 0 Set.univ Set.infinite_univ (fun s _ => by rw [← PP_eq_prod_sub, hc s, zero_mul])
    have h2 := congrArg Multiset.card this
    simp at h2
  have E1 : (fun s => U s * (PP m' s * V' s)) = fun s => U' s * (PP m s * V s) := by
    refine idt (hU.mul (dP'.mul hV')) (hU'.mul (dP.mul hV)) a fun s hs => ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := a0 s hs
    have e1 := hR s h1
    have e2 := hR' s h2
    have hne := (hH _ h4).1
    apply mul_right_cancel₀ hne
    calc U s * (PP m' s * V' s) * H (s - 2) = (U s * H (s - 2)) * (PP m' s * V' s) := by ring
      _ = (U' s * H (s - 2)) * (PP m s * V s) := by rw [e1, e2]; ring
      _ = U' s * (PP m s * V s) * H (s - 2) := by ring
  have E2 : (fun s => C' * (U s * V' s)) = fun s => C * (U' s * V s) := by
    refine identity_theorem_one_sub_halfPlane ((differentiable_const C').mul (hU.mul hV')) ((differentiable_const C).mul (hU'.mul hV)) a fun s hs => ?_
    obtain ⟨h1, h2, h3, -, h5⟩ := a0 s hs
    have e1 := hL s h1
    have e2 := hL' s h2
    have hne := (hH _ h5).2
    apply mul_right_cancel₀ hne
    calc C' * (U (1 - s) * V' (1 - s)) * H' (s + 2) = C' * V' (1 - s) * (U (1 - s) * H' (s + 2)) := by ring
      _ = C * V (1 - s) * (U' (1 - s) * H' (s + 2)) := by rw [e1, e2]; ring
      _ = C * (U' (1 - s) * V (1 - s)) * H' (s + 2) := by ring
  have Une : ∃ s, U s ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨p, hp⟩ := Pne m
    obtain ⟨s, hs1, hs2⟩ := mul_ne_zero_of_differentiable dP hV hp hV1
    have : (fun s => PP m s * V s) = fun _ => 0 := by
      refine idt (dP.mul hV) (differentiable_const 0) a fun s hs => ?_
      obtain ⟨h1, -, h3, -, -⟩ := a0 s hs
      have e1 := hR s h1
      rw [hc s, zero_mul] at e1
      have hne := (hH _ h3).1
      have : PP m s * V s * H s = 0 := by rw [e1]; ring
      exact (mul_eq_zero.1 this).resolve_right hne
    exact (mul_ne_zero hs1 hs2) (congrFun this s)
  obtain ⟨u, hu⟩ := Une
  obtain ⟨s₃, h31, h32⟩ := mul_ne_zero_of_differentiable hU hV' hu hV2
  have hX : {s | U s * V' s ≠ 0} ∈ 𝓝 s₃ := (hU.mul hV').continuous.continuousAt.eventually_ne (mul_ne_zero h31 h32)
  have hr := polarization_condition (m.map (1 - ·) + m.map (2 - ·)) (m'.map (1 - ·) + m'.map (2 - ·)) (C / C') _ (infinite_of_mem_nhds s₃ hX) (fun s hs => by
    rw [← PP_eq_prod_sub, ← PP_eq_prod_sub]
    have e1 : U s * (PP m' s * V' s) = U' s * (PP m s * V s) := congrFun E1 s
    have e2 : C' * (U s * V' s) = C * (U' s * V s) := congrFun E2 s
    have : (U s * V' s) * (C' * PP m s) = (U s * V' s) * (C * PP m' s) := by
      calc (U s * V' s) * (C' * PP m s) = (C' * (U s * V' s)) * PP m s := by ring
        _ = C * (U' s * (PP m s * V s)) := by rw [e2]; ring
        _ = (U s * V' s) * (C * PP m' s) := by rw [← e1]; ring
    have h3 := mul_left_cancel₀ hs this
    field_simp
    linear_combination h3)
  exact hm12 m m' hr

end GeneralLinearForms.Proofs₂.CayleyShiftUniquenessKey
