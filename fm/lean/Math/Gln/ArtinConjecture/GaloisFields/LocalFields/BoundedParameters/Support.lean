import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.CuspidalSupport
set_option autoImplicit false
open NumberField
open scoped Classical
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ adicCompletionEquivOfEq transport_of_place_eq riso_pull_adicCompletionEquivOfEq)

theorem ArtinGalois.StepBoundSupport.bdSupp_holds : ArtinGalois.StepBoundSupport.BdSupp := by
  unfold ArtinGalois.StepBoundSupport.BdSupp
  intro k _ n φ π hn _ hl v a ε r hL V hV
  obtain ⟨σ, hs, hiso⟩ := hV
  have hI := RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds hn hs.1 hs.2 π hl
  have hv' : (WeilDeligneTheory.ptV k v).v = v := rfl
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneTheory.ptV k v) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
  have h1 : M.par (r _ n σ) = AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV k v) (Fin n) (π.loc v) := by
    rw [(LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL _ M).2.2 n σ]
    exact (RegularReciprocity.WeilDeligneComparison₂.recI (WeilDeligneTheory.ptV k v) n π _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => π.loc u) (underlyingRep₂ σ) hI)).symm
  have h2 : M.par V = M.par (r _ n σ) := (((WeilDeligneDictionary.pIso (LocalCorrespondence.lf v) M n).1 _ _).1 hiso).symm
  have good := (RamanujanSelberg.satakeLocalComponentProperties_holds k n π v).1
  have hdm : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV k v) (π.loc v)) := by
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card good, Fintype.card_fin]; exact hn
  unfold ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage
  rw [(WeilDeligneDictionary.Fin1.parameterTemperedCompat_holds (LocalCorrespondence.lf v) M n V).2, h2, h1]
  exact ArtinGaloisProofs.bdSupp.sup_iff _ (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp hdm) _ (LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal good)
