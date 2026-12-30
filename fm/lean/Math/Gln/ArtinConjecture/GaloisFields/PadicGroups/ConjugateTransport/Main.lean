import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WeilDeligne
set_option autoImplicit false
theorem ArtinGalois.AutomorphicHeckeAnalysis.L8.xTrEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.L8.XTrEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L8.XTrEx ArtinGalois.AutomorphicHeckeAnalysis.L8.TrEx
  intro hT _ _ _ k _ _ w r σb
  exact ⟨ArtinGaloisProofs.ConjugateCompletionIso.tr w σb, ArtinGaloisProofs.ConjugateCompletionIso.trp_self_tr w σb, ArtinGaloisProofs.ConjugateCompletionIso.tr_generic w σb,
    ArtinGaloisProofs.ConjugateCompletionIso.exponentBound_transport hT.llc w σb, fun σ₂' h D m τ s =>
      ArtinGaloisProofs.ConjugateCompletionIso.gam_eq D τ _ _ (ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_transport w σb σ₂' h) s⟩
