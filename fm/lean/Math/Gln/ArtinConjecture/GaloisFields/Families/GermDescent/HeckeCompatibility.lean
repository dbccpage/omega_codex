import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.ClosedPointIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalars

set_option autoImplicit false

open scoped NumberField Classical

noncomputable section

theorem ArtinGalois.IntegralGermMap.germ_hecke_compatibility_holds : ArtinGalois.IntegralGermMap.ImpAt_F2c := by
  unfold ArtinGalois.IntegralGermMap.ImpAt_F2c ArtinGalois.IntegralGermMap.H1G ArtinGalois.IntegralGermMap.H2G ArtinGalois.IntegralGermMap.IsIntegralGermMap ArtinGalois.IntegralGermMap.DescAt
  intro U V K0 _ _ hS hH1 hH2 intg hφ
  exact ArtinGaloisProofs.ReflectedHeckePolynomial.hecke_compatibility_of_closed_point_identity U V K0 hS hH1 hH2 intg hφ
