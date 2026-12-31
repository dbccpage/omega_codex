import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.CellsCoverCone

set_option autoImplicit false

theorem ArtinGalois.TFanR.koecherCellsMeetRays_holds : ArtinGalois.TFanR.KoecherCellsMeetRays := by
  unfold ArtinGalois.TFanR.KoecherCellsMeetRays
  intro KA E _ _ _ Ω S H x hx
  exact ArtinGaloisProofs.KoecherBodySupportingFunctional.main KA Ω S H x hx
