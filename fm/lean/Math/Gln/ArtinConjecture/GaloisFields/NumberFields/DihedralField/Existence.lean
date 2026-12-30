import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.ExistenceFromChebotarev

set_option autoImplicit false

theorem ArtinGalois.BNodes13.dihedralClassExists_holds : ArtinGalois.BNodes13.DihedralClassExists := by
  unfold ArtinGalois.BNodes13.DihedralClassExists
  intro hB hC p _ d1 d2 d3 d4 d5
  exact ArtinGaloisProofs.CoboundaryFieldConstruction.main hB hC p d5
