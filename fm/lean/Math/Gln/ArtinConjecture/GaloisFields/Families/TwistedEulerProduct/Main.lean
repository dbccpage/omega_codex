import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.ProductFormula
set_option autoImplicit false

theorem ArtinGalois.Fam.TwistedEulerPolynomials₂.n_join_holds : ArtinGalois.Fam.TwistedEulerPolynomials₂.N_join := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomials₂.N_join
  exact ArtinGaloisProofs.TwistedEulerPolynomials₂.join
