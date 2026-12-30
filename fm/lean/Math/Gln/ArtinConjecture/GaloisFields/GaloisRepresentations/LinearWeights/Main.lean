import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.LinearDataChebotarev

set_option autoImplicit false

theorem ArtinGalois.BNodes15.linearWeights_holds : ArtinGalois.BNodes15.LinearDataExistenceReduction := by
  intro h6 h8 hB hC hA p _ d1 d2 d3 d4 d5
  obtain ⟨d6, h⟩ := h6 hB hC p d1 d2 d3 d4 d5
  exact ⟨d6, fun d7 => h8 hA p d1 d2 d3 d4 d5 d6 h d7⟩
