import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.Model
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModel.HeckeCocycle
import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.HeckePolynomialStatement
set_option autoImplicit false

namespace ArtinGalois.ModelHeckePolynomial
open ArtinSoluble.Main

def HeckePolynomialOfGaloisInvariance : Prop := ArtinGalois.Fam.HeckePolynomialGaloisInvariant → ArtinGalois.Fam.CanHyp → ArtinGalois.J3.F_R_hecke_H

def F_R_hecke_h : Prop := ArtinGalois.Fam.HeckePolynomialGaloisInvariant → ArtinGalois.Fam.CanHyp → ArtinGalois.J3.F_R_hecke

end ArtinGalois.ModelHeckePolynomial
