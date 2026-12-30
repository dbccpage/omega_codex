import Gln.ArtinConjecture.GaloisFields.LFunctions.SupercuspidalPlaces.FamilyMember
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.EllipticSupercuspidal.ellipticSupercuspidalOfLocalSpan_holds : ArtinGalois.AutomorphicHeckeAnalysis.EllipticSupercuspidal.EllipticSupercuspidalOfLocalSpan := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EllipticSupercuspidal.EllipticSupercuspidalOfLocalSpan ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue.FamilySupercuspidalGenericAll ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro hSL k _ _ k' L K _ _ hS T gc hB g R
  refine ⟨0, fun n _ O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw hN S M _ _ _ r _ => ?_⟩⟩⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SupercuspidalFamilyLocalValue.FamilySupercuspidalGeneric
  intro i μ _ f _ _ _ v hv c t
  have hvS : v.1 ∈ Tw.S := Finset.mem_subtype.1 hv
  have hsp := ArtinGaloisProofs.EllipticSupercuspidalDual.split_of_mem hvS
  refine ⟨fun h a ε rr hL S' _ σ₁ σb σ₂ _ _ _ ω E _ _ hD hloc o => ?_, fun h => absurd hsp h⟩
  obtain ⟨t', ht', f', hM⟩ := ArtinGaloisProofs.EllipticSupercuspidalDual.mem_ex Tw i
  obtain ⟨m, hm, φ, hφ⟩ := f'
  have hmn : m = 2 * n + 1 := hM.1.1.trans hN
  subst hmn
  have hl := (hloc o).2.2 t' ht' φ hφ hM
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hwS : (g.Qs v h).w ∈ Tw.Sd ∪ Tw.Sf := hw ▸ hvS
  have hsc1 : (E.τ₁ o).SC := by
    rcases Finset.mem_union.1 hwS with hd | hf
    · have hE := hM.2.2.2.1 _ hd
      have hEll := ArtinGaloisProofs.TensorFunctionalEquation.ell_of_elliptic hSL ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds i.1 _
        (⟨2 * n + 1, hm, φ, hφ⟩ : RamanujanSelberg.Form k) hl.1 hE (E.τ₁ o) hl
      exact ArtinGalois.EllipticWhittakerLocal.ellipticSupercuspidalClaim_holds _ _ _ (E.τ₁ o) (by omega) hEll
    · obtain ⟨σ', hl', hsc⟩ := (hM.2.2.2.2 _ hf).2
      exact ArtinGaloisProofs.PureDataAtPlaces.iso_sc (ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq hm hl' hl) hsc
  have hsc2 : (E.τ₂ o).SC := ArtinGaloisProofs.EllipticSupercuspidalDual.sc_of_dual hL hm hsc1 (hD o)
  exact ⟨hsc1, ArtinGaloisProofs.SupercuspidalGeneric.gen _ (by omega) hsc1, hsc2, ArtinGaloisProofs.SupercuspidalGeneric.gen _ (by omega) hsc2⟩
