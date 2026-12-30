import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.Transport
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.rootsPt3_holds : ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.RootsPt3 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.DualFrobeniusRoots.RootsPt3 ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.RootsPt
  intro _ _ L2 X2 hD k _ _ k' L K _ _ hS T r c t S hP a ε rr hr w
  exact ⟨fun σ hσ Φ hΦ => ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.clause1 X2 L2 hD hP hr w σ hσ Φ hΦ,
    fun σb σ₂ hσb htr Φ hΦ => ArtinGaloisProofs.FrobeniusRootsInertiaInvariants.clause2 X2 L2 hD hP hr w σb σ₂ hσb htr Φ hΦ⟩
