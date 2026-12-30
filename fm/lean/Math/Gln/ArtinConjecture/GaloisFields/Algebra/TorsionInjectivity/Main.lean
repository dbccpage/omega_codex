import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.TorVanishing
import Gln.ArtinConjecture.GaloisFields.Algebra.TorsionInjectivity.TensorInjective

set_option autoImplicit false

theorem ArtinGalois.TorVanishingStrictness.torQC_holds : ArtinGalois.TorVanishingStrictness.TorVanishingRegularCokernel := by
  unfold ArtinGalois.TorVanishingStrictness.TorVanishingRegularCokernel
  intro p _ Q _ _ hinj H2 H3 M _ _ k hp hX m hm
  exact ArtinGaloisProofs.TorsionRegularSequence.main p Q hinj H2 H3 M k hp hX m hm
