import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalars

set_option autoImplicit false

open scoped Classical

theorem ArtinGalois.IntegralGermMap.germ_properties_holds : ArtinGalois.IntegralGermMap.LargeScalarJetModelAssembly := by
  unfold ArtinGalois.IntegralGermMap.LargeScalarJetModelAssembly
  intro hG hF1 hR1 polarization_condition hR3 hD hF2 hI hDesc B Δ hF h104 hM c hL hLF S x₀ x₁ r₀ r₁ hcS hAt Q hQP auxDataAdmissible
  obtain ⟨Gr, hGr, hK⟩ := hG B Δ c hF hL
  obtain ⟨Bz, M, h1, h2, h3, h4⟩ := hM c hL Gr hGr
  let U : ArtinGalois.JG.At := ⟨B, Δ, hF, c, hL, S, x₀, x₁, r₀, r₁, hcS, hAt, Q, hQP, auxDataAdmissible, Gr, hGr, hK, Bz, M, h1, h2, h3, h4⟩
  obtain ⟨V⟩ := hF1 U
  refine ⟨ArtinGalois.JG.GermOf U V, ⟨fun A _ _ _ hJ π hπ => ?_⟩, fun K0 _ h5 h6 => ?_⟩
  · obtain ⟨ρ, hρ, hl⟩ := hR1 U V A hJ π hπ
    exact ⟨ρ, hl, polarization_condition U V A hJ π hπ ρ hρ, hR3 U V A hJ π hπ ρ hρ, hD U V A hJ π hπ ρ hρ⟩
  · obtain ⟨a1, a2⟩ := hLF Gr hGr K0 h5 h6
    exact hF2 U V K0 h5 h6 a1 a2 (hI U V) (hDesc h104 U K0 h5 h6)
