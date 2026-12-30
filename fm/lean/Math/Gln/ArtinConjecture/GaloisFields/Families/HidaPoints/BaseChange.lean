import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.BaseChangePoints
set_option autoImplicit false

theorem ArtinGalois.LevelBaseChangePoints.ptEx1N_holds : ArtinGalois.LevelBaseChangePoints.PtEx1N := by
  unfold ArtinGalois.LevelBaseChangePoints.PtEx1N
  intro _ _ _ _ _ hBB
  unfold ArtinGalois.LevelBaseChangePoints.BaseChangePointExistsOne ArtinGalois.ZV.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits X hX Z z _ hzL hzR R Y hY x hx
  exact ArtinGaloisProofs.IwasawaFiniteOrderFactorization.onHidaFamily_of_isBaseChangeFamily Sl hX hzL hzR hY (hBB J D c A 𝔊 φ0 𝓕 a b Sl Bz hSeed hcyc hΩ hN hFits) hx
