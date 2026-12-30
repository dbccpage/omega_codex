import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.DescentAtLevel
set_option autoImplicit false

theorem ArtinGalois.Fam.DescendedFormExistence.n_join_holds : ArtinGalois.Fam.DescendedFormExistence.N_join := by
  unfold ArtinGalois.Fam.DescendedFormExistence.N_join
  exact ArtinGaloisProofs.DescendedFormExistence.join
