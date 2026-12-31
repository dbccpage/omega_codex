import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EntireFunctionLemmas

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.GammaAnalyticDivisibility

theorem main : GeneralLinearForms.GammaMultiplicativity.St_div := by
  intro u w hu hw hw0 hord
  have hwa : ∀ s, AnalyticAt ℂ w s := fun s => hw.analyticAt s
  have hua : ∀ s, AnalyticAt ℂ u s := fun s => hu.analyticAt s
  have hfin : ∀ s, analyticOrderAt w s ≠ ⊤ := by
    intro s hs
    rw [analyticOrderAt_eq_top] at hs
    apply hw0
    have hon : AnalyticOnNhd ℂ w Set.univ := fun z _ => hwa z
    have := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s) hs
    funext z
    exact this (Set.mem_univ z)
  have loc : ∀ s, ∃ h : ℂ → ℂ, AnalyticAt ℂ h s ∧ ∀ᶠ z in 𝓝 s, u z = h z * w z := by
    intro s
    obtain ⟨g, hg, hgs, hgw⟩ := (hwa s).analyticOrderAt_ne_top.1 (hfin s)
    have hle : ((analyticOrderNatAt w s : ℕ) : ℕ∞) ≤ analyticOrderAt u s := by
      rw [Nat.cast_analyticOrderNatAt (hfin s)]; exact hord s
    obtain ⟨k, hk, hku⟩ := (natCast_le_analyticOrderAt (hua s)).1 hle
    refine ⟨fun z => k z / g z, hk.div hg hgs, ?_⟩
    filter_upwards [hgw, hku, hg.continuousAt.eventually_ne hgs] with z h1 h2 h3
    rw [h1, h2]
    simp only [smul_eq_mul]
    field_simp
  choose h hh hhe using loc
  have hpun : ∀ s, ∀ᶠ z in 𝓝[≠] s, w z ≠ 0 := by
    intro s
    rcases (hwa s).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
    · exact absurd (analyticOrderAt_eq_top.2 h1) (hfin s)
    · exact h1
  refine ⟨fun z => if w z = 0 then h z z else u z / w z, ?_, ?_⟩
  · intro s
    have hev : (fun z => if w z = 0 then h z z else u z / w z) =ᶠ[𝓝 s] h s := by
      have h2 := hpun s
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [hhe s, h2] with z hz1 hz2
      by_cases hzs : z = s
      · subst hzs
        by_cases hwz : w z = 0
        · simp [hwz]
        · simp only [hwz, if_false]
          rw [hz1]; field_simp
      · have hwz : w z ≠ 0 := hz2 hzs
        simp only [hwz, if_false]
        rw [hz1]; field_simp
    exact ((hh s).congr hev.symm).differentiableAt
  · intro s
    by_cases hws : w s = 0
    · simp only [hws, if_true]
      have := (hhe s).self_of_nhds
      rw [this, hws]
    · simp only [hws, if_false]
      field_simp

end GeneralLinearForms.Proofs₂.GammaAnalyticDivisibility
