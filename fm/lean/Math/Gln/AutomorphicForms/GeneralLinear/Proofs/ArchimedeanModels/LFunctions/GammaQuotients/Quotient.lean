import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open Complex Filter Topology

namespace GeneralLinearForms.Proofs₂.GammaQuotient
open GeneralLinearForms.ArchimedeanModels

theorem main : St_quo := by
  intro F G hF hG ⟨s₁, hs₁⟩ hv
  have haF : ∀ s, AnalyticAt ℂ F s := fun s => hF.analyticAt s
  have haG : ∀ s, AnalyticAt ℂ G s := fun s => hG.analyticAt s
  have hnt : ∀ s₀, analyticOrderAt G s₀ ≠ ⊤ := by
    intro s₀ ht
    have he := analyticOrderAt_eq_top.1 ht
    have := (show AnalyticOnNhd ℂ G Set.univ from fun s _ => haG s).eq_of_eventuallyEq (g := fun _ => 0) (fun s _ => analyticAt_const) (z₀ := s₀) he
    exact hs₁ (by rw [this])
  have loc : ∀ s₀, ∃ h : ℂ → ℂ, AnalyticAt ℂ h s₀ ∧ ∀ᶠ z in 𝓝[≠] s₀, G z ≠ 0 ∧ F z / G z = h z := by
    intro s₀
    obtain ⟨g₁, hg₁, hg₁0, hGe⟩ := (haG s₀).analyticOrderAt_ne_top.1 (hnt s₀)
    set κ := analyticOrderNatAt G s₀ with hκ
    have hκe : (κ : ℕ∞) = analyticOrderAt G s₀ := Nat.cast_analyticOrderNatAt (hnt s₀)
    have hFo : (κ : ℕ∞) ≤ analyticOrderAt F s₀ := by
      refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (haF s₀)).2 fun i hi => hv s₀ i fun a ha => ?_
      exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (haG s₀)).1 hκe.le a (by omega)
    obtain ⟨f₁, hf₁, hFe⟩ := (natCast_le_analyticOrderAt (haF s₀)).1 hFo
    refine ⟨fun z => f₁ z / g₁ z, hf₁.div hg₁ hg₁0, ?_⟩
    have hg₁n : ∀ᶠ z in 𝓝 s₀, g₁ z ≠ 0 := hg₁.continuousAt.eventually_ne hg₁0
    have h3 := (hGe.and (hFe.and hg₁n)).filter_mono (nhdsWithin_le_nhds (s := {s₀}ᶜ))
    filter_upwards [h3, self_mem_nhdsWithin] with z ⟨h1, h2, h4⟩ hz
    have hz' : (z - s₀) ^ κ ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    refine ⟨by rw [h1]; exact smul_ne_zero hz' h4, ?_⟩
    rw [h1, h2, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hz']
  let E : ℂ → ℂ := fun s => limUnder (𝓝[≠] s) fun z => F z / G z
  have hEv : ∀ s, G s ≠ 0 → E s = F s / G s := by
    intro s hs
    have hc : ContinuousAt (fun z => F z / G z) s := (hF s).continuousAt.div (hG s).continuousAt hs
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hEh : ∀ s₀ (h : ℂ → ℂ), AnalyticAt ℂ h s₀ → (∀ᶠ z in 𝓝[≠] s₀, G z ≠ 0 ∧ F z / G z = h z) → ∀ᶠ z in 𝓝 s₀, E z = h z := by
    intro s₀ h hh he
    have h0 : E s₀ = h s₀ := by
      have ht : Tendsto (fun z => F z / G z) (𝓝[≠] s₀) (𝓝 (h s₀)) :=
        (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.mono fun z hz => hz.2.symm)
      exact ht.limUnder_eq
    have h1 := eventually_nhdsWithin_iff.1 he
    filter_upwards [h1] with z hz
    by_cases hzs : z = s₀
    · rw [hzs, h0]
    · obtain ⟨ha, hb⟩ := hz hzs
      rw [hEv z ha, hb]
  refine ⟨E, fun s₀ => ?_, fun s => ?_⟩
  · obtain ⟨h, hh, he⟩ := loc s₀
    exact (hh.congr ((hEh s₀ h hh he).mono fun z hz => hz.symm)).differentiableAt
  · by_cases hs : G s = 0
    · have : F s = 0 := by
        have := hv s 0 (fun a ha => by
          have : a = 0 := by omega
          subst this; simpa using hs)
        simpa using this
      rw [this, hs, zero_mul]
    · rw [hEv s hs, mul_div_cancel₀ _ hs]

end GeneralLinearForms.Proofs₂.GammaQuotient
