import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.BaseFieldPoints
set_option autoImplicit false

theorem ArtinGalois.LevelBaseChangePoints.ptEx0N_holds : ArtinGalois.LevelBaseChangePoints.PtEx0N := by
  unfold ArtinGalois.LevelBaseChangePoints.PtEx0N
  intro _ _ _ _
  unfold ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsZero ArtinGalois.ZV.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits X hX Z z _ hzL hzR R hR x hx
  exact ArtinGaloisProofs.SliceFamilyZeroChain.onHidaFamily_of_chain_length_zero Sl hX hzL hzR hR hx
