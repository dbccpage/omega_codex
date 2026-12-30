import Gln.ArtinConjecture.GaloisFields.Families.CoefficientEnlargement.InjectiveLocal
set_option autoImplicit false
theorem ArtinGalois.ReciprocityTheoremAssembly.n_K_l4_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_l4 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_K_l4 ArtinGalois.ReciprocityTheoremAssembly.K_l4 ArtinGalois.ReciprocityTheoremAssembly.AllR
  intro _ hF _ _ hco _ B Δ hRec D₀ 𝓦 hW het
  exact ArtinGaloisProofs.rk_l4.law_enl_of_law_et hF hco hRec hW het
