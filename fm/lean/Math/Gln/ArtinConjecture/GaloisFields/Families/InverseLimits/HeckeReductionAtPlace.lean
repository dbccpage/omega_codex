import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.HeckeReduction
set_option autoImplicit false

theorem ArtinGalois.Fam.limTopW_holds : ArtinGalois.Fam.LimTopW := by
  unfold ArtinGalois.Fam.LimTopW
  intro B D c W0 n j cc w kk ψ0 _ h0
  exact ArtinGalois.Fam.limTop_holds B D c W0 n j cc w kk ψ0 h0
