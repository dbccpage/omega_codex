import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ShiftStatement
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.PlaceExistence
set_option autoImplicit false

theorem ArtinGalois.Fam.ShiftedDatumTransfer.n_join_holds : ArtinGalois.Fam.ShiftedDatumTransfer.N_join := by
  unfold ArtinGalois.Fam.ShiftedDatumTransfer.N_join
  exact ArtinGaloisProofs.ShiftedDatumTransfer.join
