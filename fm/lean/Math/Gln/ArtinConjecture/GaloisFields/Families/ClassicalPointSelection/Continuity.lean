import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.LocalContinuity
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.GroupRingContinuity
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.UltrafilterLimit
set_option autoImplicit false

theorem ArtinGalois.Fam.F12_one.p_cont_holds : ArtinGalois.Fam.F12_one.P_cont := ArtinGaloisProofs.CharacterContinuity.p_cont

theorem ArtinGalois.Fam.CharacterContinuity.pAxCont_holds : ArtinGalois.Fam.CharacterContinuity.PAxCont := ArtinGaloisProofs.CharacterContinuity.pAxCont

theorem ArtinGalois.Fam.CharacterContinuity.n_lim_holds : ArtinGalois.Fam.CharacterContinuity.N_lim := by
  unfold ArtinGalois.Fam.CharacterContinuity.N_lim
  exact fun hFr => ArtinGaloisProofs.CharacterContinuity.lim_of ArtinGaloisProofs.CharacterContinuity.pAxCont hFr
