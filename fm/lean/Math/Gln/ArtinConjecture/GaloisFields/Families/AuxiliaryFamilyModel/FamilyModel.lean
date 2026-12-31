import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.LevelEquality
set_option autoImplicit false

theorem ArtinGalois.ModelFromHalves.family_model_holds : ArtinGalois.ModelFromHalves.ModelFirstHalfOfFamily := by
  unfold ArtinGalois.ModelFromHalves.ModelFirstHalfOfFamily ArtinGalois.J3.F_R_model_X
  intro hF B Δ c G Bz _ hBz S hS
  obtain ⟨X, hX⟩ := hF B Bz G.D c G.𝔊 G.φ0 G.fam S.K ⟨hBz.ι, hBz.E⟩ (fun g => hS.K g)
  have hX' : X.IsClassicalPointFamily G.fam := ⟨hX.pts, hX.rank, hX.forms, hX.old, hX.level⟩
  exact ⟨X, hX', ArtinGaloisProofs.LevelPrimeEquality.level_eq G hS hX'⟩
