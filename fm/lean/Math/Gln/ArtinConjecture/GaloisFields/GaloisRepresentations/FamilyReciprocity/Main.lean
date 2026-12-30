import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.DeterminantBaseChange
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.m_recip_holds : ArtinGalois.ReciprocityTheoremAssembly.M_recip := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.M_recip
  intro hF _ hext hC B Δ Bz hM
  exact ⟨ArtinGaloisProofs.ReciprocityGaloisIdentification.setEx hF hC hM, ⟨fun x => ArtinGaloisProofs.ReciprocityGaloisIdentification.ex hext hM x,
    fun x x' f hE hf hHT ρ ρ' h h' g' g hgg => ArtinGaloisProofs.ReciprocityGaloisIdentification.bc hext hM x x' f hE hf hHT ρ ρ' h h' g' g hgg⟩⟩
