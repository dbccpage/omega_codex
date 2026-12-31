import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.IrreducibleNoBreak

set_option autoImplicit false

theorem ArtinGalois.BNodes2.b1_2p_holds : ArtinGalois.BNodes2.B1_2p := by
  unfold ArtinGalois.BNodes2.B1_2p
  intro p _ b κ H U r N hκ hht hWD hirr i
  exact ArtinGaloisProofs.IrreducibleNoBreak.main hκ hht hWD hirr i
