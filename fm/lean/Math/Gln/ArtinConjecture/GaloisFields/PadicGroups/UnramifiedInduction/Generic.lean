import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.GenericOfSmallParameter
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.URep2.uGen_holds : ArtinGalois.AutomorphicHeckeAnalysis.URep2.GenericOfSmallParameter₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.URep2.GenericOfSmallParameter₂
  intro hL0 x n τ hn hsm
  obtain ⟨a, ε, r, hL⟩ := hL0.2.2.1
  exact ArtinGaloisProofs.GenericOfSmallParameter.gen_of_small hL0 a ε r hL x n τ hn (hsm a ε r hL)
