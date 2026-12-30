import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EqualRoots

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.GammaAnalyticityBasic

theorem main : GeneralLinearForms.GammaMultiplicativity.EntireCrossElimination := by
  intro D f₁ f₂ h₁ h₂ N a b hD hne df₁ df₂ dh₁ dh₂ dN N0 hyp s
  have an : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → AnalyticOnNhd ℂ u Set.univ := fun hu => hu.differentiableOn.analyticOnNhd isOpen_univ
  have du : Differentiable ℂ (fun s => f₁ s * h₂ s - f₂ s * h₁ s) := (df₁.mul dh₂).sub (df₂.mul dh₁)
  have hloc : ∀ s ∈ D, N s * (f₁ s * h₂ s - f₂ s * h₁ s) = 0 := by
    intro s hs
    obtain ⟨e1, e2, e3⟩ := hyp s hs
    by_cases hN : N s = 0
    · rw [hN, zero_mul]
    · have ha := e3 hN
      have : a s * (f₁ s * h₂ s - f₂ s * h₁ s) = 0 := by
        linear_combination h₂ s * e1 - h₁ s * e2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha
      · rw [h, mul_zero]
  obtain ⟨s₀, hs₀⟩ := hne
  have hall : (fun s => N s * (f₁ s * h₂ s - f₂ s * h₁ s)) = fun _ => (0 : ℂ) := by
    refine (an (dN.mul du)).eq_of_eventuallyEq (an (differentiable_const 0)) (z₀ := s₀) ?_
    filter_upwards [hD.mem_nhds hs₀] with s hs
    exact hloc s hs
  rcases (an dN).eq_zero_or_eq_zero_of_mul_eq_zero (an du) (fun z _ => congrFun hall z) isPreconnected_univ with h0 | h0
  · exact absurd (funext fun z => h0 z (Set.mem_univ z)) N0
  · have := h0 s (Set.mem_univ s)
    exact sub_eq_zero.mp this

end GeneralLinearForms.Proofs₂.GammaAnalyticityBasic
