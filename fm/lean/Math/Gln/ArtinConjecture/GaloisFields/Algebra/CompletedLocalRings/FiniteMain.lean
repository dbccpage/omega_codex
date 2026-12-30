import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Generation
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Injectivity
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Etale
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.hatFinite_holds : ArtinGalois.ReciprocityTheoremAssembly.HatFinite := by
  intro S T _ _ _ _ _ 𝔮 _
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing S T
  refine ⟨fun 𝔭 _ F hF => ⟨ArtinGaloisProofs.AdicCompletionFacts.part_finite F hF, ArtinGaloisProofs.AdicCompletionFacts.part_closure F hF, ?_,
    fun Q _ hQ => ArtinGaloisProofs.AdicCompletionFacts.part_etale F hF Q hQ⟩, fun L _ y σ h => ArtinGaloisProofs.AdicCompletionFacts.part_field 𝔮 L y σ h⟩
  intro hS _ hT hinj hR
  haveI := hS
  haveI := hT
  haveI := hR
  exact ArtinGaloisProofs.AdicCompletionFacts.part_inj F hF hinj
