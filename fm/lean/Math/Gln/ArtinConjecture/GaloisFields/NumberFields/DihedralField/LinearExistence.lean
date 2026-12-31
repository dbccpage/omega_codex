import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.LinearConstruction

set_option autoImplicit false

theorem ArtinGalois.BNodes15.i6LinEx_holds : ArtinGalois.BNodes15.I6LinEx := by
  unfold ArtinGalois.BNodes15.I6LinEx
  intro hB hC p _ d1 d2 d3 d4 d5
  exact ArtinGaloisProofs.b1_i6lin.main hB hC p d1 d2 d3 d4 d5
