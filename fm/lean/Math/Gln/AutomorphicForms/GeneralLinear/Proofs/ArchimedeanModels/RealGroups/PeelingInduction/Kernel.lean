import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open Complex MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.PeelingKernel
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker

theorem main : LeadingFunctionalVanishing := by
  intro 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' σ₀ H i₀ s₀ ℓ' hH hL v hv h
  obtain ⟨ν, ℓ₀, hT, he⟩ := hL.top
  have h0 : ∀ s : ℂ, σ₀ < s.re → H i₀ ⟨v, hv⟩ s = 0 := by
    intro s hs
    rw [(hH.eq i₀ ⟨v, hv⟩ s hs).2]
    have : DiagonalMellinTransform μ R ℓ z v (i₀, s) = 0 := by
      unfold DiagonalMellinTransform UnitsIntegral TwistedWhittakerCoefficient
      simp [h]
    simp [this]
  have hz : H i₀ ⟨v, hv⟩ = fun _ => 0 := by
    have hd := hH.en i₀ ⟨v, hv⟩
    have ha : AnalyticOnNhd ℂ (H i₀ ⟨v, hv⟩) Set.univ := fun s _ => hd.analyticAt s
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun s _ => analyticAt_const
    refine ha.eq_of_eventuallyEq hb (z₀ := ((σ₀ + 1 : ℝ) : ℂ)) ?_
    have ho : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show σ₀ < (((σ₀ + 1 : ℝ) : ℂ)).re by simp)] with s hs
    exact h0 s hs
  have := he ⟨v, hv⟩
  rw [this, hT.2.1, hz]
  simp

end GeneralLinearForms.Proofs₂.PeelingKernel
