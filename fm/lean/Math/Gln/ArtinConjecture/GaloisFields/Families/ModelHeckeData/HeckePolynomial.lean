import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.HeckePolynomialOnAxis
set_option autoImplicit false

theorem ArtinGalois.ModelHeckePolynomial.model_heckePolynomial_holds : ArtinGalois.ModelHeckePolynomial.HeckePolynomialOfGaloisInvariance := by
  unfold ArtinGalois.ModelHeckePolynomial.HeckePolynomialOfGaloisInvariance
  exact fun hI hC => ArtinGaloisProofs.HeckeAxisLocal.hecke_H_of hI hC
