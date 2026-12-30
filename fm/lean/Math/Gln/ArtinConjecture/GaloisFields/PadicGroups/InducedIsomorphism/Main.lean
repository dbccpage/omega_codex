import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducedIsomorphism.LocalEmbedding
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.aF2IsoOf2_holds : ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.InducedEmbedsOfGlobalIdOfSmall := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness.InducedEmbedsOfGlobalIdOfSmall
  intro hG hS
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbedsInLocalComponent
  intro hIn hFO hTr hSat a ε rec hL k _ _ r Z hr Sg x S f e t V l ρ R H H' sz v σ σ' hE hGd hEx hf0 hD hHV hHV'
    hexp hX hv hSP hdual
  obtain ⟨hre, U, hsum, hU⟩ := hG hIn hFO hTr hSat a ε rec hL k r Z hr Sg x S f e t V l ρ R H H' sz v σ σ' hE hGd
    hEx hf0 hD hHV hHV' hexp hX hv hSP hdual
  refine ArtinGaloisProofs.LocalInductionIsomorphism.local_iso hS hL l ρ (fun i => ⟨0, by simp, R.cen i⟩) (fun i => ?_) v
    (fun i => (hIn.dic.satU k (l.m i) (ρ i) v).1) _ hre σ' U hsum hU
  obtain ⟨b, hb⟩ := l.β.surj i
  exact (l.e i ⟨b, hb⟩).pos
