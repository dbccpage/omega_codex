import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem indexLeLevelDimension_of (hA : CongruentEigenvectorBound) (hS : EigensystemSeparation) (hAC : ArtinGalois.UnitaryFormCount.AbsCount) (hW : PadicCoefficientSystemExists) (hDe : SplitPlaceDecomposition) (hH : HeckeD)
    (hSp : ConstituentSpanning) : IndexLeLevelDimension := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ N₀ σ₀ hC h₁ m m' θ hm hmm' hθ hθ'
  obtain ⟨hfd, hI⟩ := hA k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hAC hW hDe hH hSp hC h₁ m m' θ hm hmm' hθ hθ'
  obtain ⟨I, hIok, r, Ny, σ, hind, hcl, hle⟩ :=
    hS k n unr so p ι κ l M i w₁ W₀ N₀ σ₀ hH hSp hC h₁ m m' θ hm hmm' hθ hθ' hfd
  exact ⟨r, Ny, σ, hind, hcl, (hI I hIok).trans hle⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
