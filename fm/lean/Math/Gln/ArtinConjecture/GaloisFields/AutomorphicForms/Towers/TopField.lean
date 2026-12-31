import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.TopFieldAssembly
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.TopField
set_option autoImplicit false

theorem ArtinGalois.TopFieldAssembly.topFieldT3_holds : ArtinGalois.TopFieldAssembly.TopFieldT3 := by
  unfold ArtinGalois.TopFieldAssembly.TopFieldT3
  exact ArtinGaloisProofs.topField.assemble
