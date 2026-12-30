import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.AxisStatement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.HermiteFiniteness

set_option autoImplicit false

theorem ArtinGalois.Fam.axisGen_holds : ArtinGalois.Fam.AxisGen := by
  unfold ArtinGalois.Fam.AxisGen
  intro p _ G Gv c Pv hG hPv
  exact ArtinGaloisProofs.B3axis.exists_isW G Gv hG c Pv hPv
