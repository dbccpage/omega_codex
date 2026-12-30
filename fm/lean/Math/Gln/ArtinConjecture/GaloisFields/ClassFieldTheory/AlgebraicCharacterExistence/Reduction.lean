import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.InertiaConjugation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.HodgeTateTransport
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.CMField
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Weights
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Characters

set_option autoImplicit false

namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem algEx_of (h0 : V0P) (hL : LocOrd) : ArtinGalois.BNodes14.AlgEx :=
  of_split cmOf wtM (charsP h0 hL) inertP characterConjugationInverse_holds htMove

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
