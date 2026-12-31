import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilParameters.RestrictedKernelOpen
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.CharacterRestrictionTraces.resChar_holds : ArtinGalois.CharacterRestrictionTraces.ResChar := by
  unfold ArtinGalois.CharacterRestrictionTraces.ResChar
  intro x y e μ hμ
  refine ⟨μ.comp (ArtinGaloisProofs.resChar.rW e), ?_, ?_⟩
  · exact Subgroup.isOpen_of_mem_nhds _ (ArtinGaloisProofs.resChar.ker_nhds e μ hμ)
  · intro g' g h
    show μ (ArtinGaloisProofs.resChar.img e g') = μ g
    rw [(LocalCorrespondence.exIm LocalCorrespondence.exAll' x y e g').unique (ArtinGaloisProofs.resChar.img_spec e g') h]
