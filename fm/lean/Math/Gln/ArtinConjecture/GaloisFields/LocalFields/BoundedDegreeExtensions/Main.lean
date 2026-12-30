import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.LocalExtensionsFinite
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedDegreeExtensions.RootPermutations
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.locFin_holds : ArtinGalois.ReciprocityTheoremAssembly.LocFin := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.LocFin
  intro p _ d
  exact ArtinGaloisProofs.BoundedDegreeKrasner.main d
