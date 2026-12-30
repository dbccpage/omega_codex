import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness.Pole
open Filter Topology Complex

theorem not_analyticOnNhd_of_eq {f g : ℂ → ℂ} {c : ℝ} (hg : AnalyticOnNhd ℂ g {s | 2 < s.re})
    (unbounded : ∀ M, ¬ ∀ᶠ s : ℝ in 𝓝[>] 2, ‖g s‖ ≤ M)
    (h : ∀ s : ℂ, c < s.re → 2 < s.re → f s = g s) :
    ¬ AnalyticOnNhd ℂ f (insert 2 {s | 2 < s.re}) := by
  intro hf
  obtain ⟨t, hc, h₂⟩ := ((eventually_gt_atTop c).and (eventually_gt_atTop 2)).exists
  have equal : Set.EqOn f g {s | 2 < s.re} := by
    refine (hf.mono (Set.subset_insert _ _)).eqOn_of_preconnected_of_eventuallyEq (z₀ := (t : ℂ)) hg
      (convex_halfSpace_re_gt 2).isPreconnected h₂ ?_
    filter_upwards [(continuous_re.tendsto t).eventually_const_lt hc,
      (continuous_re.tendsto t).eventually_const_lt h₂] using h
  have bounded : Tendsto (fun s : ℝ => ‖f s‖) (𝓝 2) (𝓝 ‖f 2‖) :=
    (hf 2 (.inl rfl)).continuousAt.norm.tendsto.comp (continuous_ofReal.tendsto 2)
  refine unbounded (‖f 2‖ + 1) ?_
  filter_upwards [nhdsWithin_le_nhds (bounded.eventually_le_const (lt_add_one _)),
    self_mem_nhdsWithin] with s h hs
  rwa [← equal (x := s) hs]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness.Pole
