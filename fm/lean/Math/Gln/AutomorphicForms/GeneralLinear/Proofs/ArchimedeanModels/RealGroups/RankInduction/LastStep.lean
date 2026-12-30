import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.NoPole

open Complex

namespace GeneralLinearForms.Proofs₂.LastStep₂
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker

theorem main : NoPoleOnRightHalfPlane → St_last → EntireFamilyLeadingCoefficientExists → LeadingFunctionalOfPole := by
  intro npr last top1 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' σ₀ H s₁ hH hT
  have hd : 0 < (dd 𝕜 : ℝ) := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this
  obtain ⟨i₀, s₀, h1, h2, h3⟩ := last (fun i s => TPo (H i) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i, s)) s) (1 / (dd 𝕜 : ℝ)) σ₀ 1 (-1) 0 s₁ (by positivity)
    (npr 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' σ₀ H hH) hT
  have hc : ((1 / (dd 𝕜 : ℝ) : ℝ) : ℂ) = 1 / (dd 𝕜 : ℂ) := by push_cast; rfl
  rw [hc] at h2 h3
  have hne : ∃ v s, H i₀ v s ≠ 0 := by
    obtain ⟨v, m, _, hm⟩ := h1
    refine ⟨v, ?_⟩
    by_contra hc
    push_neg at hc
    have : H i₀ v = fun _ => 0 := funext hc
    rw [this] at hm
    exact hm (by simp)
  obtain ⟨ν, ℓ₀, hTop⟩ := top1 𝒱 (H i₀) s₀ (hH.en i₀) hne
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ℓ₀
  refine ⟨i₀, s₀, g, ⟨ν, ℓ₀, hTop, fun v => ?_⟩, h1, h2, ?_⟩
  · have := congrArg (fun L : 𝒱 →ₗ[ℂ] ℂ => L v) hg
    simpa using this
  · rw [sub_eq_add_neg]; exact h3

end GeneralLinearForms.Proofs₂.LastStep₂
