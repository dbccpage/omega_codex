import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.ShintaniCauchy
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.TruncatedCauchySum
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.Littlewood
set_option autoImplicit false
open Matrix Finset
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs.cauchyTr_holds : ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs.CauchyTr := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.CasselmanShalikaIntegralInputs.CauchyTr
  intro m x y h
  have t := ArtinGaloisProofs.TruncatedCauchyIdentity.trunc x y h
  convert t using 1
  · funext l
    rw [ArtinGaloisProofs.LittlewoodSchurIdentity.schur_eq l x, ArtinGaloisProofs.LittlewoodSchurIdentity.schur_eq l y]
  · simp only [prod_inv_distrib]
