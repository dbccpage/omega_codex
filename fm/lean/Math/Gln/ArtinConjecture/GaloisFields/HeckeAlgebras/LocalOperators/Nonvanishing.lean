import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.NonvanishingOfLift
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.LocalOperatorCount
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeIrreducibilityTrace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.CongruenceFixedDimension
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.ProductLevelLocalAction
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.localHeckeOperatorsOfCount_holds : ArtinGalois.Fam.LocalHeckeOperatorsOfCount := by
  unfold ArtinGalois.Fam.LocalHeckeOperatorsOfCount ArtinGalois.Fam.FormPartLocalHeckeOperator
  intro hCO _ hQC _ _ hP2 _ _ _ hFl _ _ B D c W0 hyp226 hNS n χ f φ hfin hm hF hsph hE πU hπ
  obtain ⟨c1, hc1⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hF.2.1 hE.1 πU hπ
  obtain ⟨c2, hc2⟩ := ArtinGaloisProofs.ProductLevelLocalAction.lev hfin hE hyp226
  obtain ⟨c3, hc3⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hE
  obtain ⟨c4, hc4⟩ := hCO B D c W0 hyp226 hNS n χ f φ hfin hm hF.2.1 hF.1 hsph hE πU hπ
  refine ⟨max (max c1 c2) (max c3 c4), fun cc hcc o ψh hψh w hw h0 hh0 hh hlift σ hσ Tk hTk => ?_⟩
  have hcc1' : c1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have hcc2' : c2 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have hcc3' : c3 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcc
  have hcc4' : c4 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcc
  have hpos : 0 < Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) := by
    obtain ⟨d, hd, hdim⟩ := ArtinGalois.Fam.formDim_holds B D hyp226 hNS n χ φ hF hsph
    rw [((hc4 cc hcc4' o).1 hF).2 d hdim]
    exact hd
  obtain ⟨hcc1, hnm⟩ := hc3 cc hcc3'
  obtain ⟨m, sC, hsig⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  obtain ⟨U', Uw, hprod, hUw, hcl⟩ := hc1 cc hcc1' o _ sC hsig
  obtain ⟨eH, hinj, hsl, hrange, hT', hU, hPM, hH⟩ := hcl D.β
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
  obtain ⟨hL, hcg⟩ := (hc2 cc hcc2').2 U' Uw hprod hUw S hS Set.subset_union_left
  have hN0 : 0 < D.N := (lastIndex₂ D).pos
  let Φ : RamanujanSelberg.Form D.K := ⟨D.N, hN0, φ, hF.1⟩
  obtain ⟨σw, hσw, rfl⟩ : ∃ σw : ∀ v : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf v) D.N, (∀ v, ArtinGalois.Aut.Loc v φ (σw v)) ∧ σw w = σ := by
    choose σ0 hσ0 using fun v => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' Φ (N := D.N) rfl hsph v
    refine ⟨Function.update σ0 w σ, fun v => ?_, Function.update_self ..⟩
    rcases eq_or_ne v w with rfl | h
    · rw [Function.update_self]; exact hσ
    · rw [Function.update_of_ne h]; exact hσ0 v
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
  have hok : ∀ u ∈ LevelSubgroup D n cc, IsCommutingRightTranslation e w0 u := by
    intro u hu
    refine isCommutingRightTranslation_all e hL he w0 (fun v a => InLocalLevelSubgroup D n cc v a) (fun v a ha k hk => ?_) (fun a ha => ?_)
      (fun v hv a ha => ?_) fun v => ArtinGaloisProofs.OperatorTransferNebentypus.levelSubgroup_mem.1 hu v
    · have hKv : Uw v = ArtinGaloisProofs.NebentypusLocalLevels.NebentypusLocalLevel f cc hnm v :=
        SetLike.coe_injective ((hUw v).trans (ArtinGaloisProofs.NebentypusLocalLevels.coe_Uloc_eq_UpLoc hcc1 hnm v).symm)
      rw [hKv] at hk ⊢
      have hla := (ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc1 v a).2 ha
      obtain ⟨hk1, hk2⟩ := hk
      show _ ∈ ArtinGaloisProofs.NebentypusLocalLevels.nebentypusKernelLevel f cc hnm
      rw [map_mul, map_mul, map_inv]
      refine ⟨mul_mem (mul_mem (inv_mem hla) hk1) hla, ?_⟩
      rw [hnm _ (mul_mem (inv_mem hla) hk1) _ hla, hnm _ (inv_mem hla) _ hk1, hk2, mul_one,
        ← hnm _ (inv_mem hla) _ hla, inv_mul_cancel, ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hnm]
    · have h : a ∈ (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) := by
        rw [hcg w hw]; exact ha.1 hw
      exact h
    · rw [hL.2.2.1 v hv, ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
      refine ha.2.2.2 fun h => hv (Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono ?_ h))
      rintro x ((hx | hx) | hx)
      · exact Or.inl hx
      · exact Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hx)
      · exact Or.inr hx
  have hplace : ∀ v, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v → v ≠ w → ∃ v' : hS.toFinset, v'.1 = v ∧ v' ≠ w0 := fun v hv hne =>
    ⟨⟨v, hS.mem_toFinset.2 (Or.inl hv)⟩, rfl, fun h => hne (congrArg Subtype.val h)⟩
  have hsU : ∀ v, StOp eH hsl e w0 (cohomologyEndomorphism D.β (cochainMapOfHom D (o.U v))) := by
    rintro ⟨v, hv⟩
    obtain ⟨v', rfl, hne⟩ := hplace v (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun x hx => Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hx)) hv)
      (fun h => notP_of hw (h ▸ hv))
    have hp := ArtinGaloisProofs.LevelGaloisStability.p_mem hv
    have hπ0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ ⟨v'.1, hv⟩)
    exact u_stable eH hsl hinj e hL he w0 v' hne _ (fun a => by split_ifs <;> simp [hπ0]) _
      ((map_ne_zero B.iC).2 (ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne (basic D) ⟨v'.1, hp⟩ hπ0)) fun t ψ h1 h2 h3 x => hU ⟨v'.1, hv⟩ hp t ψ h1 h2 h3 x
  have hsR : ∀ (v : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (plus : Bool) (k : ℕ),
      (if plus then k ≤ B.b + 1 else k ≤ B.b) →
      StOp eH hsl e w0 (cohomologyEndomorphism D.β (cochainMapOfHom D (if plus then o.P v k else o.M v k))) := by
    rintro ⟨v, hv⟩ plus k hk
    obtain ⟨x, hx, hov⟩ := id hv
    unfold ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂ at hx
    split at hx
    · exact hx.elim
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨⟨emb, hemb⟩, -⟩ := ArtinGalois.Fam.eUnif_holds B D j n v hov
    have hu0 : emb (D.unif j n) ≠ 0 := (map_ne_zero emb).2 fun h => by
      have h' := D.hunif j n
      rw [h, map_zero] at h'
      exact WithZero.exp_ne_zero h'.symm
    obtain ⟨v', rfl, hne⟩ := hplace v (ArtinGaloisProofs.LevelSubgroupCompactOpen.in_mono (fun _ h => Or.inr h) hv) (fun h => notRn_of hw (h ▸ hv))
    refine u_stable eH hsl hinj e hL he w0 v' hne _ (fun a => ?_) _ one_ne_zero fun t ψ h1 h2 h3 x => by
      rw [one_smul]; exact hPM ⟨v'.1, hv⟩ k plus hk j n hov emb hemb t ψ h1 h2 h3 x
    split_ifs <;> simp [hu0]
  have hsub := selectedPart_le_eigenspacePreimage eH hsl hinj o hT' hG hev
  obtain ⟨ψR, Tl, hR, hTl, hEnd⟩ := loc_op e hL he w0 hw hcg h0 hh0 hh hlift
  have hiff := ArtinGaloisProofs.LocalOperatorNonvanishing.ne_iff eH hsl hinj e ((hFl D.K D.N φ Uw σw hF.1 hsph hσw (fun v => (hL.2.2.2.1 v).1)
      (Filter.eventually_cofinite.2 (hS.subset fun v hv => not_not.1 fun h => hv (hL.2.2.1 v h)))).2) w0
    (UnitPartEigenspace o D.β) hsub (psi_ex eH hsl hinj e w0 _ _ hrange hok)
    (fun a Ψ hΨ z hz => selectedPart_stable eH hsl e o hsU (fun v j hj => hsR v true j hj) (fun v j hj => hsR v false j hj)
      (t_stable eH hsl hinj e hL he w0 hw o hT' hev) hΨ z hz) hpos
    Tl (cohomologyEndomorphism D.β (cochainMapOfHom D (ψh hh)))
    (fun z hz => (hH hh _ ψR (hψh hh) hR z).symm.trans (hEnd ⟨eH z, hsub hz⟩))
  rw [hiff]
  obtain ⟨Rs, h1, h2⟩ := ArtinGaloisProofs.LocalOperatorNonvanishing.lift_reps hw hlift
  exact ArtinGaloisProofs.LocalOperatorNonvanishing.t_iff (σw w) (Uw w) _ (hcg w hw) Tl Tk fun u => by
    rw [hTk Rs h1 h2, hTl Rs h1 h2, ArtinGaloisProofs.LocalOperatorNonvanishing.fixEq_coe]
