import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.HodgeTateWeight
set_option autoImplicit false
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open ArtinGalois.Fam

theorem ArtinGalois.Fam.CharacterHodgeTateWeights.etaSmall_holds : ArtinGalois.Fam.CharacterHodgeTateWeights.EtaSmall := by
  unfold ArtinGalois.Fam.CharacterHodgeTateWeights.EtaSmall
  intro ins B D A η hA j0 χ hJ hχ P hO hS j hj
  rw [ArtinGaloisProofs.ConjugateHodgeTateWeights.loc_eq A hO j]
  have h1 := ArtinGaloisProofs.ConjugateHodgeTateWeights.hodgeTate_weight_eX ins A η hA j0 χ hJ hχ P hO hS j hj
  refine ⟨h1.1, fun γ => ArtinGaloisProofs.ConjugateHodgeTateWeights.ht_move (k := D.F) inferInstance hj _ γ _ h1.1 ?_⟩
  exact (ArtinGaloisProofs.ConjugateHodgeTateWeights.hodgeTate_weight_eX ins A η hA j0 χ hJ hχ P hO hS _ (TotallyRealModularity.H.i.induces_conjEmbedding γ hj)).2
