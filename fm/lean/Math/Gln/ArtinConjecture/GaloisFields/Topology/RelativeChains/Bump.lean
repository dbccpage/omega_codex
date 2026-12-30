import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.BumpIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z
open scoped Classical

theorem ArtinGalois.SmallRelativeCycleSubdivision.bump_holds : ArtinGalois.SmallRelativeCycleSubdivision.Bump := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.Bump
  intro K _ _ N X o ε c'' c' T hS hc'' hc hT σ hσ hex
  obtain ⟨i₀, hns⟩ := hex
  have hpos : 0 < Fintype.card X.ι := Fin.pos i₀
  obtain ⟨t₀, ρ, hρ, hball, hgood⟩ := ArtinGaloisProofs.v6_bump.good_coords hT hpos hσ hc i₀ hns
  refine ⟨fun z => ((ArtinGaloisProofs.v6_bump.fv X σ t₀ ρ z : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact Complex.continuous_ofReal.comp_continuousOn (ArtinGaloisProofs.v6_bump.continuousOn_coneBump hT hpos hσ hball a)
  · intro g z
    show ((ArtinGaloisProofs.v6_bump.fv X σ t₀ ρ (X.vertexAction₂ g z) : ℝ) : ℂ) = ((ArtinGaloisProofs.v6_bump.fv X σ t₀ ρ z : ℝ) : ℂ)
    rw [ArtinGaloisProofs.v6_bump.coneBump_vertexAction hT hpos hσ]
  · intro z hz
    show ((ArtinGaloisProofs.v6_bump.fv X σ t₀ ρ z : ℝ) : ℂ) = 0
    rw [ArtinGaloisProofs.v6_bump.fv_eq_zero_of_short hT hpos hσ hS (fun t ht => (hgood t ht).1) hz, Complex.ofReal_zero]
  · intro σ' hσ' hne y hy
    show ((ArtinGaloisProofs.v6_bump.fv X σ t₀ ρ (y, X.tag σ') : ℝ) : ℂ) = 0
    rw [ArtinGaloisProofs.v6_bump.fv_eq_zero_of_ne_translate hT hpos hσ hσ' hne hy, Complex.ofReal_zero]
  · exact ArtinGaloisProofs.v6_bump.int_ne hT hpos hσ hρ hball (fun t ht => (hgood t ht).2)
