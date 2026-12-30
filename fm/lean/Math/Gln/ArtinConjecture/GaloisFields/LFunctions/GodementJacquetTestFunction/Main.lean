import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GrowthAndConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.Volume
set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Z.jpssInGodementJacquetSpan_holds : ArtinGalois.Z.JPSSInGodementJacquetSpan := by
  unfold ArtinGalois.Z.JPSSInGodementJacquetSpan
  exact ArtinGaloisProofs.GodementJacquetBox.jpss_in_godementJacquet_span

theorem ArtinGalois.Z.jpssInGodementJacquetSpanOfGrowth_holds : ArtinGalois.Z.JPSSInGodementJacquetSpanOfGrowth := by
  unfold ArtinGalois.Z.JPSSInGodementJacquetSpanOfGrowth
  intro _ _ _
  exact ArtinGalois.Z.jpssInGodementJacquetSpan_holds
