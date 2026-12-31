import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.SplitTotallyReal

set_option autoImplicit false

theorem ArtinGalois.BNodes2.dihedralStepTotallyRealClaims_holds : ArtinGalois.BNodes2.DihedralStepTotallyRealClaims := by
  unfold ArtinGalois.BNodes2.DihedralStepTotallyRealClaims
  intro p _ d1 d2 d3 d4 d5 d6
  exact ArtinGaloisProofs.DecompositionGroupSplitting.claims d6
