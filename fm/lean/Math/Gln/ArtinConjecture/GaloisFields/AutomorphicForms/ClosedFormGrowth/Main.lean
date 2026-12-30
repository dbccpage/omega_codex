import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedFormGrowth.DerivativeGrowth
set_option autoImplicit false
open NumberField ArtinGalois.Z
noncomputable section

theorem ArtinGalois.Z.etaGr2_holds : ArtinGalois.Z.EtaGr2 := by
  unfold ArtinGalois.Z.EtaGr2 ArtinGalois.Z.ForallSetups
  intro K _ _ N X n
  exact ArtinGaloisProofs.z6eta.main X n

theorem ArtinGalois.Z.etaGr_holds : ArtinGalois.Z.EtaGr := by
  unfold ArtinGalois.Z.EtaGr ArtinGalois.Z.ForallSetups
  intro K _ _ N X n k
  obtain ⟨M, hM⟩ := ArtinGaloisProofs.z6eta.main X n
  exact ⟨M + k, fun dual η hη a => hM k dual η hη a⟩
