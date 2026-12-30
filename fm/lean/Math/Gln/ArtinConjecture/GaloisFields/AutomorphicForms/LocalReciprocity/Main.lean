import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.IrreducibleWeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.EllipticSupercuspidal
set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.localReciprocityOfSphericalSpace_holds : ArtinGalois.AutomorphyLiftingGlobalData.LocalReciprocityOfSphericalSpace := fun hA hSp hC =>
  ArtinGaloisProofs.SatakeLocalReciprocity.localReciprocity_of_satake hA.2.2.1 hA.2.2.2.1 hSp hC

theorem ArtinGalois.AutomorphyLiftingGlobalData.ellipticSupercuspidalOfDictionary_holds : ArtinGalois.AutomorphyLiftingGlobalData.EllipticSupercuspidalOfDictionary := fun hA hE =>
  ArtinGaloisProofs.SatakeLocalReciprocity.ellipticIsSupercuspidal_of_locExists hA.2.1 hE
