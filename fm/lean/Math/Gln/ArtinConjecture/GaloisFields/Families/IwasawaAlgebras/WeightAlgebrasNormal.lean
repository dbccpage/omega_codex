import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerHypotheses
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebras.NoetherianNormal
set_option autoImplicit false
namespace ArtinGalois.HidaTowerFiniteness

theorem normFin_holds : ArtinGalois.HidaTowerFiniteness.NormFin := by
  unfold ArtinGalois.HidaTowerFiniteness.NormFin
  intro B D c
  exact ArtinGaloisProofs.IwasawaAlgebraNormality.normFin B D c

end ArtinGalois.HidaTowerFiniteness
