import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.HermiteFiniteness
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.CosetRepresentatives

set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.c_axis_holds : ArtinGalois.AutomorphyLiftingGlobalData.C_axis := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.C_axis ArtinGalois.BNodes.ForAllGlobalDataNine ArtinGalois.Data.AxisExist
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 c hc Pv hPv
  exact ⟨ArtinGaloisProofs.B3axis.exists_isW _ _ (ArtinGaloisProofs.B3axis.fd_G d9) c Pv hPv.1, ArtinGaloisProofs.B3axis.cosets d9⟩
