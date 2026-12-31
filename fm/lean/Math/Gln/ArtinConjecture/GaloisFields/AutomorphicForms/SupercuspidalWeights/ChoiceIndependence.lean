import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WhittakerUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mt.localValueUniqueClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mt.LocalValueUniqueClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mt.LocalValueUniqueClaim ArtinGalois.AutomorphicHeckeAnalysis.Mt.LocalValueUnique
  intro hy k _ _ k' L K _ _ hS T gc hk g n O hn Tw hN i τ
  refine ⟨fun v h Φv φ φ' σ₁ σ₂ σ₁' σ₂' b b' hm hl hd hb hm' hl' hd' hb' => ?_,
    fun v h Φv φ φ' σ σ' b b' hm hl hb hm' hl' hb' => ?_⟩
  · have i1 := ArtinGaloisProofs.WhittakerKirillovProducts.loc_same (Nat.succ_pos _) (ArtinGaloisProofs.WhittakerKirillovProducts.mem_sat hm hm') hl hl'
    have i2 := ArtinGaloisProofs.WhittakerKirillovProducts.dual_uniq hd (ArtinGaloisProofs.WhittakerKirillovProducts.dual_of_iso i1 hd')
    exact ArtinGaloisProofs.WhittakerKirillovProducts.split_uniq _ Φv i1 i2 hb hb'
  · have i1 := ArtinGaloisProofs.WhittakerKirillovProducts.loc_same (Nat.succ_pos _) (ArtinGaloisProofs.WhittakerKirillovProducts.mem_sat hm hm') hl hl'
    exact ArtinGaloisProofs.WhittakerKirillovProducts.inert_uniq _ _ Φv i1 hb hb'
