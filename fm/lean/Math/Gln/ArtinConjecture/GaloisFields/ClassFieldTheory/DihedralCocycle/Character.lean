import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.CharacterLocalData
set_option autoImplicit false
namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem x_chi_holds : ArtinGalois.AutomorphyLiftingGlobalData.X_chi := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.X_chi
  intro _ hG hL
  exact ArtinGaloisProofs.DihedralCharacterConstruction.dihedralCharacter_of_globMinus_locNonInv hG hL

end ArtinGalois.AutomorphyLiftingGlobalData
