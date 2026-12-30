import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ContinuousModels

set_option autoImplicit false
open scoped Classical NumberField Matrix Polynomial
noncomputable section

theorem ArtinGalois.BNodes33.impWeak_holds : ArtinGalois.BNodes33.ImpWeak := by
  unfold ArtinGalois.BNodes33.ImpWeak
  intro C h p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hx
  obtain ⟨E₀, hfin, h⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9 hC hx
  refine ⟨E₀, hfin, fun d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hq hok => ?_⟩
  obtain ⟨Gm, hI, hF⟩ := h d10 S x₀ x₁ r₀ r₁ hE hAt d11 Q hq hok
  refine ⟨Gm, ⟨?_⟩, hF⟩
  intro A _ _ _ hA π hπ
  obtain ⟨ρ, hL, rest⟩ := hI.jets A hA π hπ
  obtain ⟨A₀, f, ρ₀, ho, -, hm⟩ := hL.model
  exact ⟨ρ, ⟨⟨A₀, f, ρ₀, ho, hm⟩, hL.red⟩, rest⟩
