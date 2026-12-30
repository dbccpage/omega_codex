import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EqualRoots

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.GammaAnalyticDomination

theorem main : GeneralLinearForms.GammaMultiplicativity.St_dom := by
  intro f g h hf hg hh f0 hfg s
  have an : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → AnalyticOnNhd ℂ u Set.univ := fun hu => hu.differentiableOn.analyticOnNhd isOpen_univ
  rcases (an hf).eq_zero_or_eq_zero_of_mul_eq_zero (an (hg.sub hh))
    (fun z _ => by simp only [Pi.sub_apply]; rw [mul_sub, hfg z, sub_self]) isPreconnected_univ with h0 | h0
  · exact absurd (funext fun z => h0 z (Set.mem_univ z)) f0
  · have := h0 s (Set.mem_univ s)
    simpa [sub_eq_zero] using this

end GeneralLinearForms.Proofs₂.GammaAnalyticDomination
