import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.SupportAtOnePlace
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalHeckeOperator
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.ProductLevelLocalAction
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.localHeckeActionOfComparison_holds : ArtinGalois.Fam.LocalHeckeActionOfComparison := by
  unfold ArtinGalois.Fam.LocalHeckeActionOfComparison ArtinGalois.Fam.FormPartLocalHeckeAction
  intro _ hQC _ _ hP2 _ _ _ _ _ _ B D c W0 hyp226 hNS n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c1, hc1⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hF.2.1 hE.1 πU hπ
  obtain ⟨c2, hc2⟩ := ArtinGaloisProofs.ProductLevelLocalAction.lev hfin hE hyp226
  refine ⟨max c1 c2, fun cc hcc o ψh hψh w hw hh hAt a hAct z hz => ?_⟩
  obtain ⟨m, sC, hsig⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  obtain ⟨U', Uw, hprod, hUw, hcl⟩ := hc1 cc (le_of_max_le_left hcc) o _ sC hsig
  obtain ⟨eH, hinj, hsl, _, hT, _, _, hH⟩ := hcl D.β
  let S : Set (RamanujanSelberg.Pl D.K) := Bad D n ∪ {v | ¬ ∃ a, RamanujanSelberg.Sat v φ a}
  have hS : S.Finite := by
    refine bad_fin.union ?_
    have := hsph
    unfold ArtinGalois.Aut.Sph at this
    exact Filter.eventually_cofinite.1 this
  have hex : ∀ v, ∃ a, v ∉ S → RamanujanSelberg.Sat v φ a := fun v => by
    by_cases h : ∃ a, RamanujanSelberg.Sat v φ a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (Or.inr h) h'⟩
  choose A hA using hex
  obtain ⟨hL, hcg⟩ := (hc2 cc (le_of_max_le_right hcc)).2 U' Uw hprod hUw S hS Set.subset_union_left
  have hN0 : 0 < D.N := (lastIndex₂ D).pos
  let Φ : RamanujanSelberg.Form D.K := ⟨D.N, hN0, φ, hF.1⟩
  choose σw hσw using fun v => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' Φ (N := D.N) rfl hsph v
  have hlam : lamOf χ = basic D := by
    unfold lamOf
    simp [hm]
  have hwt : HasWt (basic D) φ := hlam ▸ hF.2.2.1
  obtain ⟨e, he⟩ := ((hP2 D).2 (basic D) sC hsig U' Uw S Φ A rfl hS hL hsph hA).2.2 σw hσw hwt
  have hev : ∀ v : PlaceOutsideLevel D n, v.1 ∉ S → ∀ i, 0 < i → i ≤ D.N → B.iC (f (T D c n v i)) = ev D v.1 i (A v.1) := by
    intro v hv i hi hiN
    obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF v
    obtain ⟨ψ1, h1, h2, h3⟩ := id ha
    rw [← ArtinGaloisProofs.IsobaricFromComparison.satake_eq_of_mem_span Φ hsph h1 h2 h3 (hA v.1 hv), hE.2 v i a hi hiN ha, RingEquiv.apply_symm_apply]
    rfl
  have hwS : w ∈ S := Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun v hv => Or.inl hv.1) hw)
  let w0 : hS.toFinset := ⟨w, hS.mem_toFinset.2 hwS⟩
  have hG : ∀ v, v ∉ S → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v := fun v hv h => hv (Or.inl h)
  have hsub := selectedPart_le_eigenspacePreimage eH hsl hinj o hT hG hev
  obtain ⟨ψR, Tl, hR, hTl, hEnd⟩ := loc_op e hL he w0 hw hcg (ArtinGaloisProofs.LocalHeckeFunction.h0f hh w)
    (ArtinGaloisProofs.LocalHeckeFunction.isH0_h0f hw hh) hh (ArtinGaloisProofs.LocalHeckeFunction.isLift hw hh hAt)
  have hsc := ArtinGaloisProofs.LocalHeckeFunction.loc_scalar hw hh hAt (σw w) (Uw w) (hcg w hw) a (hAct _ (hσw w)) Tl hTl
  have hQ := (hH hh _ ψR (hψh hh) hR z).symm.trans (hEnd ⟨eH z, hsub hz⟩)
  rw [hsc, AlgHom.commutes, Module.algebraMap_end_apply] at hQ
  apply hinj
  rw [hQ, hsl]
  rfl
