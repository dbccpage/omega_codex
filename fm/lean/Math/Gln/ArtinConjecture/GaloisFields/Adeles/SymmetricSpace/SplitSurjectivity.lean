import Gln.ArtinConjecture.GaloisFields.Adeles.SymmetricSpace.NormOne
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
theorem ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.surjS_holds : ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.SplitComponentSurjective := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.SplitComponentSurjective
  intro k _ _ g N v hv y
  have hw : ArtinGalois.PW.conjOf v.1 ≠ v.1 := hv
  have hw' : v.1 ≠ ArtinGalois.PW.conjOf v.1 := fun h => hw h.symm
  refine ⟨⟨ArtinGaloisProofs.SplitPairSurjectivity.ConjugateComponentMatrix g.c v.1 y, (ArtinGaloisProofs.SplitPairSurjectivity.ConjugateComponentMatrix g.c v.1 y).map g.c,
    ArtinGaloisProofs.SplitPairSurjectivity.key g.c g.hc v.1 y hw, ArtinGaloisProofs.SplitPairSurjectivity.key' g.c g.hc v.1 y hw⟩, ?_, ?_⟩
  · exact Units.ext (ArtinGaloisProofs.SplitPairSurjectivity.key g.c g.hc v.1 y hw)
  · apply Units.ext
    show (ArtinGaloisProofs.SplitPairSurjectivity.ConjugateComponentMatrix g.c v.1 y).map (ArtinGaloisProofs.SplitPairSurjectivity.ev v.1) = y.val
    rw [ArtinGaloisProofs.SplitPairSurjectivity.symmetricSpaceMatrix_map g.c v.1 y _ (fun x => x) (fun _ => 0) 0 (fun x => ArtinGaloisProofs.SplitPairSurjectivity.d_self v.1 x)
      (fun x => ArtinGaloisProofs.SplitPairSurjectivity.conj_localInclusion_snd_of_ne g.c g.hc v.1 v.1 hw' x)
      (by rw [ArtinGaloisProofs.SplitPairSurjectivity.e_val]
          show (1 : v.1.adicCompletion k) - (ArtinGaloisProofs.SplitPairSurjectivity.d v.1 1).2 v.1 -
            (g.c (ArtinGaloisProofs.SplitPairSurjectivity.d v.1 1)).2 v.1 = 0
          rw [ArtinGaloisProofs.SplitPairSurjectivity.d_self, ArtinGaloisProofs.SplitPairSurjectivity.conj_localInclusion_snd_of_ne g.c g.hc v.1 v.1 hw']
          simp)]
    simp [ArtinGaloisProofs.SplitPairSurjectivity.map_zero_fun]
