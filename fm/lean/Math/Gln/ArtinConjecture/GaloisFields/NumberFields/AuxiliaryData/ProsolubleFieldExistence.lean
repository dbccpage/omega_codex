import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence

set_option autoImplicit false

theorem ArtinGalois.BNodes13.auxiliaryFieldDatumExists_holds : ArtinGalois.BNodes13.AuxiliaryFieldDatumExists := by
  unfold ArtinGalois.BNodes13.AuxiliaryFieldDatumExists
  intro h p _ d1 d2 d3 d4 d5 d6 d7 d8 d9
  obtain ⟨Ω, hΩ⟩ := h p d1 d2 d3 d4 d5 d6 d7 d8 d9
  exact ⟨⟨Ω, hΩ⟩⟩
