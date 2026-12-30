import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.Existence
set_option autoImplicit false

namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem dihedralFieldOfPoitouTate_holds : DihedralFieldOfPoitouTate := by
  intro _ hC _ p _ d1 d2 d3
  exact ArtinGaloisProofs.DihedralFieldConstruction.main hC p d1 d2 d3

end ArtinGalois.AutomorphyLiftingGlobalData
