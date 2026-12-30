import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.FrobeniusRoots
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.FromSatakeReciprocity

set_option autoImplicit false

namespace ArtinGalois.BNodes45

theorem rootsJ_holds : ArtinGalois.BNodes45.RootsJ := by
  unfold ArtinGalois.BNodes45.RootsJ
  exact fun hSR hLE => ArtinGaloisProofs.FrobeniusEigenvalueRoots₂.rootsStep_of_inputs hSR hLE

end ArtinGalois.BNodes45
