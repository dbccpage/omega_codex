import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.GeneratorAction
set_option autoImplicit false

theorem ArtinGalois.Fam.convolutionIdentityOfFaithful_holds : ArtinGalois.Fam.ConvolutionIdentityOfFaithful := by
  unfold ArtinGalois.Fam.ConvolutionIdentityOfFaithful
  exact ArtinGaloisProofs.HeckeGeneratorEvaluation.core
