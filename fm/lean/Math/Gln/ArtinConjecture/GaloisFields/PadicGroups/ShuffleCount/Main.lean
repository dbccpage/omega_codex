import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.GeneralisedEigenspace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.ShuffleEigenvalues
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section

theorem ArtinGalois.PrincipalSeriesJacquet.principalSeriesEigenspaceDim_holds : ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesEigenspaceDim := by
  unfold ArtinGalois.PrincipalSeriesJacquet.PrincipalSeriesEigenspaceDim
  intro x n C h i c ϖ χ hi hc hχ A B hP
  haveI : FiniteDimensional ℂ (ArtinGalois.PrincipalSeriesJacquet.JacquetEigenspaceOfRep (ArtinGalois.PrincipalSeriesJacquet.restrictedRightTranslation (ArtinGalois.PrincipalSeriesJacquet.PS C) h) i χ) :=
    ArtinGaloisProofs.JacquetEigenFiniteDim.finiteDimensional_jacquetEigenspaceRep _ (ArtinGaloisProofs.JacquetEigenFiniteDim.admis C h) i χ
  rw [ArtinGaloisProofs.GenEigenPartAdditive.jacquetGenEigenspaceOfRep_eq, Submodule.finrank_map_subtype_eq, ArtinGaloisProofs.ShuffleOrbitFiltration.count h hχ hc,
    ArtinGaloisProofs.ShuffleOrbitFiltration.card_shuffles_eq_shuffleCount h hχ hc hi hP]
