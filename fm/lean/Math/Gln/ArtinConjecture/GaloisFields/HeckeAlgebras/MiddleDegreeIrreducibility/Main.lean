import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeIrreducibilityTrace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.NormalisingElements
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.Burnside.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
open ArtinGaloisProofs.TensorFactorIrreducibility

theorem heckeIrreducibleOfLocalLines_holds : HeckeIrreducibleOfLocalLines := by
  unfold HeckeIrreducibleOfLocalLines HeckeIrreducibleOfComparison FormPartHeckeIrreducible
  intro hOrdinaryLocalLineOrZero hTwoBlockLocalLineOrZero hGen hQA hQC hIntg hGK hP2 h42 h43 hGenIn hFl hSMO hLLC hLocIrr
  intro B D c W0 hyp226 hNS n χ f φ hfin hm hF hs hE πU hπ
  obtain ⟨φ', hcu, hwt, hE', hsat⟩ := ArtinGaloisProofs.TensorFactorIrreducibility.new_form hSMO hm hF hs hE
  have hlev := hF.2.1
  obtain ⟨c1, hc1⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hlev hE.1 πU hπ
  obtain ⟨c2, hc2⟩ := hOrdinaryLocalLineOrZero h42 hGenIn hGen hSMO hLLC hIntg hGK B D c hyp226 hNS n χ f φ' hfin hm hlev hcu.1 hcu.2
    hE' hwt πU hπ
  obtain ⟨c3, hc3⟩ := hTwoBlockLocalLineOrZero h43 hGenIn hGen hSMO hLLC hGK B D c hyp226 hNS n χ f φ' hfin hm hlev hcu.1 hcu.2 hE'
  obtain ⟨c4, hc4⟩ := ArtinGaloisProofs.ProductLevelExistence.main B D c W0 n χ f ⟨hyp226, hNS, hfin, hm, hlev, hE.1⟩
  refine ⟨max (max c1 c2) (max (max c3 c4) 1), fun cc hcc o ψ hψ W hW hstab => ?_⟩
  obtain ⟨m, σ, hσ⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  obtain ⟨U', Uw, hP, hUw, hcoh⟩ := hc1 cc (by omega) o (Fin m → ℂ) σ hσ
  obtain ⟨e, einj, esemi, erange, eT, eU, eR, eH⟩ := hcoh D.β
  obtain ⟨U'', Uw'', hP'', hUw'', -, hnorm'', -⟩ := hc4 cc (by omega)
  have hnorm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ U', u⁻¹ * v * u ∈ U' := by
    have hUU : U'' = U' := by
      ext g
      rw [mem_prod hP'', mem_prod hP]
      refine forall_congr' fun w => ?_
      rw [← SetLike.mem_coe, hUw'', ← hUw, SetLike.mem_coe]
    intro u hu v hv
    have := hnorm'' u⁻¹ (inv_mem hu) v (hUU ▸ hv)
    rw [inv_inv, hUU] at this
    exact this
  have hLev := ArtinGaloisProofs.ProductLevelGenEigenspace.lev_of hyp226 hfin hE.1 (show 1 ≤ cc by omega) hP hUw
  have hSfin := hLev.2.1
  have hoc := hLev.2.2.2.1
  have h1 : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 := by
    obtain ⟨w, -⟩ := hLev.2.2.2.2
    have := one_mem (Uw w)
    rw [← SetLike.mem_coe, hUw] at this
    exact this.2 1 ⟨by simp, by simp⟩
  choose A hA using fun w : RamanujanSelberg.Pl D.K => show ∃ a, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → RamanujanSelberg.Sat w φ' a by
    by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ := hsat w h; exact ⟨a, fun _ => ha⟩
  have hN : 0 < D.N := B.fp.out.pos
  choose σw hσw using fun w : RamanujanSelberg.Pl D.K => ArtinGaloisProofs.StrongMultiplicityOneSatake₂.loc_ex hN φ' hcu.1 hcu.2 w
  have hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w)) :=
    (hFl D.K D.N φ' Uw σw hcu.1 hcu.2 hσw (fun w => (hoc w).1) hP.2).2
  let Φ : RamanujanSelberg.Form D.K := ⟨D.N, hN, φ', hcu.1⟩
  obtain ⟨E, hEf⟩ := ((hP2 D).2 (basic D) σ hσ U' Uw _ Φ A rfl hSfin hLev hcu.2 hA).2.2 σw hσw hwt
  let GS := GeneralisedHeckeEigenspace₂ D U' σ {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} A D.β
  let g : (⨂[ℂ] w : hSfin.toFinset, Fix (σw w.1) (Uw w.1)) →ₗ[ℂ] HcV D U' σ D.β :=
    GS.subtype ∘ₗ E.symm.toLinearMap
  have hg : Function.Injective g := Subtype.val_injective.comp E.symm.injective
  have glob : ∀ (i : hSfin.toFinset) (tw : GL (Fin D.N) (i.1.adicCompletion D.K)),
      ∃ (t : FiniteAdelicGL₁₁ D) (φh : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ))
        (Tw : Fix (σw i.1) (Uw i.1) →ₗ[ℂ] Fix (σw i.1) (Uw i.1)),
        t = ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw ∧ (∀ w', w' ≠ i.1 → comp D t w' = 1) ∧ comp D t i.1 = tw.val ∧
        IsDoubleCosetHeckeOperator₃ D U' σ t φh ∧ ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw i.1) (Uw i.1) tw Tw ∧
        ∀ z, CohomologyEndomorphism₂ D U' σ φh D.β (g z) = g (upd i Tw z) := by
    intro i tw
    obtain ⟨φh, hφh⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw _ hLev (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)
    obtain ⟨Tw, hTw⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw i.1) (Uw i.1) (hoc i.1).1 (hoc i.1).2 tw
    have e1 : ∀ w', w' ≠ i.1 → comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw) w' = 1 := fun w' h => by
      show (atW D w' (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)).val = 1
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, Units.val_one]
    have e2 : comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw) i.1 = tw.val := by
      show (atW D i.1 (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)).val = tw.val
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
    exact ⟨_, φh, Tw, rfl, e1, e2, hφh, hTw, fun z => by
      rw [factorEnd_eq_map_update]; convert hEf i _ tw φh Tw e1 e2 hφh hTw z using 1 <;> (simp only [g, LinearMap.comp_apply]; congr!)⟩
  have hin : ∀ x ∈ UnitPartEigenspace o D.β, e x ∈ GS := by
    intro x hx
    simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf] at hx
    refine ArtinGaloisProofs.ProductLevelGenEigenspace.mem_GE fun w hw j ϖ hϖ t ht φh hφh => ?_
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (hx.2 ⟨w, hw⟩ j)
    refine ⟨k, ?_⟩
    have hev := hE'.2 ⟨w, hw⟩ (j.val + 1) (A w) (Nat.succ_pos _) j.isLt
      ⟨φ', ArtinGaloisProofs.DescentsExistUnique.mem_span_of_cuspidal hcu, hcu.1.ne, hA w hw⟩
    rw [ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom e esemi (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T ⟨w, hw⟩ j))) _
      (fun y => eT ⟨w, hw⟩ j ϖ t φh hϖ ht hφh y) (f (T D c n ⟨w, hw⟩ (j.val + 1))) _
      (by rw [hev]; exact (B.iC.apply_symm_apply _).symm) k x, hk, map_zero]
  have preim : ∀ x ∈ UnitPartEigenspace o D.β, ∃ y, g y = e x := fun x hx =>
    ⟨E ⟨e x, hin x hx⟩, show ((E.symm (E ⟨e x, hin x hx⟩) : GS) : HcV D U' σ D.β) = e x by
      rw [E.symm_apply_apply]⟩
  have sel : ∀ i : hSfin.toFinset, ∃ L : Submodule ℂ (Fix (σw i.1) (Uw i.1)),
      (∀ x ∈ UnitPartEigenspace o D.β, ∀ y, g y = e x → factorSupport y i ≤ L) ∧
      (Module.finrank ℂ L ≤ 1 ∨ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) i.1) := by
    intro i
    have hneb : ∀ x y, g y = e x → factorSupport y i ≤ NebentypusEigenspace f cc i.1 (σw i.1) (Uw i.1) := by
      intro x y hy
      simp only [NebentypusEigenspace, le_iInf_iff]
      intro u hu hu1 gg hgg
      have hloc : u = ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N gg :=
        ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff i.1 gg u).1 ⟨hgg, fun w' h => Units.ext (hu1 w' h)⟩)
      obtain ⟨t, φh, Tw, rfl, -, -, hφh, hTw, hact⟩ := glob i gg
      rw [← hloc] at hφh
      have hmem : e x ∈ RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) D.β := by
        rw [← SetLike.mem_coe, ← erange]; exact Set.mem_range_self x
      simp only [RightTranslationEigenspace, Submodule.mem_iInf] at hmem
      have h2 := hmem u hu φh (isRightTranslation_of_isHecke (hnorm u hu) hφh)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, ← hy] at h2
      refine (factorSupport_le_eigenspace g hg i Tw _ hact _ h2).trans fun v hv => ?_
      have hgn : ∀ h ∈ Uw i.1, gg⁻¹ * h * gg ∈ Uw i.1 := by
        intro h hh
        have hl : ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N h ∈ U' := (mem_prod hP _).2 fun w' => by
          by_cases e' : w' = i.1
          · subst e'; rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
          · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e']; exact one_mem _
        have := (mem_prod hP _).1 (hnorm u hu _ hl) i.1
        rw [hloc, map_mul, map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
        exact this
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        Submodule.subtype_apply, ← localHeckeOperator_eq_apply_of_normalizes hgn hTw v, hv, Submodule.coe_smul, sub_self]
    by_cases hiP : D.LiesAbovePlaceSet₂ D.P i.1
    · have hp := ArtinGaloisProofs.LevelGaloisStability.p_mem hiP
      have hπ0 : πU ⟨i.1, hiP⟩ ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ ⟨i.1, hiP⟩)
      obtain ⟨tw, htw⟩ := diagGL (fun a : Fin D.N => if a = lastIndex₂ D then (1 : i.1.adicCompletion D.K) else
        if Str D i.1 then πU ⟨i.1, hiP⟩ else (πU ⟨i.1, hiP⟩)⁻¹) (fun a => by split_ifs <;> simp [hπ0])
      obtain ⟨t, φh, Tw, -, e1, e2, hφh, hTw, hact⟩ := glob i tw
      refine ⟨NebentypusEigenspace f cc i.1 (σw i.1) (Uw i.1) ⊓
        gE Tw {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨i.1, hp⟩ (πU ⟨i.1, hiP⟩)‖}, fun x hx y hy => ?_, .inl ?_⟩
      · refine le_inf (hneb x y hy) (factorSupport_le_genEigenspaceSum g hg i Tw _ hact _ ?_)
        rw [hy]
        simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf] at hx
        exact exists_poly_semi B.iC e esemi (lowestWeightEigenvalue (basic D) ⟨i.1, hp⟩ (πU ⟨i.1, hiP⟩) • cohomologyEndomorphism D.β (cochainMapOfHom D (o.U ⟨i.1, hiP⟩)))
          _ (fun z => by
            rw [eU ⟨i.1, hiP⟩ hp t φh e1 (e2.trans htw) hφh z, LinearMap.smul_apply, esemi]) _
          (unit_smul_le _ _ (hx.1.1.1 ⟨i.1, hiP⟩))
      · have hh := hc2 cc (by omega) ⟨i.1, hiP⟩ hp (σw i.1) (hσw i.1) (Uw i.1) (hUw i.1) tw Tw htw hTw
        by_cases ho : ∀ v : D.P, PlaceLiesAbove i.1 v.1 → Ord (lamOf χ) v.1 (χ.χ v) i.1 φ'
        · exact (hh.1 ho).le
        · rw [hh.2 ho]; simp
    by_cases hiR : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) i.1
    · obtain ⟨j, hn0, hov⟩ : ∃ j, n ≠ 0 ∧ PlaceLiesAbove i.1 (D.q j n) := by
        obtain ⟨v, hv, hov⟩ := hiR
        unfold Datum.AuxiliaryPlaceSet₂ at hv
        split at hv
        · simp at hv
        · obtain ⟨j, rfl⟩ := hv; exact ⟨j, ‹_›, hov⟩
      obtain ⟨emb, hemb⟩ := (ArtinGalois.Fam.eUnif_holds B D j n i.1 hov).1
      have hu0 : emb (D.unif j n) ≠ 0 := (map_ne_zero emb).2 fun h => by
        have := D.hunif j n
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      choose tP htP using fun k : ℕ => diagGL (fun a : Fin D.N => if a.val < k then
        (if Str D i.1 then emb (D.unif j n) else (emb (D.unif j n))⁻¹) else (1 : i.1.adicCompletion D.K))
        (fun a => by split_ifs <;> simp [hu0])
      choose gP φP P hgP e1P e2P hφP hTP hactP using fun k : ℕ => glob i (tP k)
      let M : ℕ → Fix (σw i.1) (Uw i.1) →ₗ[ℂ] Fix (σw i.1) (Uw i.1) := fun k => P (B.b + 1 + k)
      have hh := hc3 cc (by omega) ⟨i.1, hiR⟩ j hn0 hov (σw i.1) (hσw i.1) (Uw i.1) (hUw i.1) emb hemb P M tP
        (fun k => tP (B.b + 1 + k)) (fun k _ => ⟨htP k, hTP k⟩) (fun k _ => ⟨htP _, hTP _⟩)
      have semP : ∀ k ≤ B.b + 1, ∀ z, CohomologyEndomorphism₂ D U' σ (φP k) D.β (e z) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨i.1, hiR⟩ k)) z) :=
        fun k hk => eR ⟨i.1, hiR⟩ k true hk j n hov emb hemb (gP k) (φP k) (e1P k) ((e2P k).trans (htP k)) (hφP k)
      have semM : ∀ k ≤ B.b, ∀ z, CohomologyEndomorphism₂ D U' σ (φP (B.b + 1 + k)) D.β (e z) =
          e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨i.1, hiR⟩ k)) z) :=
        fun k hk => eR ⟨i.1, hiR⟩ k false hk j n hov emb hemb (gP _) (φP _) (e1P _) ((e2P _).trans (htP _)) (hφP _)
      refine ⟨_, ?_, .inl ((em (Blk χ j n i.1 φ')).elim (fun hb => (hh.1 hb).le) (fun hb => by rw [hh.2 hb]; simp))⟩
      intro x hx y hy
      simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf] at hx
      refine le_inf (le_inf (le_inf (hneb x y hy) ?_) (le_iInf fun k => ?_)) (le_iInf fun k => ?_)
      · refine factorSupport_le_genEigenspaceSum g hg i _ _ (hactP (B.b + 1)) _ ?_
        rw [hy]
        exact exists_poly_semi B.iC e esemi _ _ (semP _ le_rfl) _ (unit_le _ (hx.1.1.2 ⟨i.1, hiR⟩))
      · refine factorSupport_le_genEigenspaceSum g hg i _ (B.iC ((-1 : Ql B.p) ^ k.val * ringZPow ((Ideal.absNorm i.1.asIdeal : ℕ) : Ql B.p)
            (((k.val * (k.val - 1) / 2 : ℕ) : ℤ) - ((k.val * B.b : ℕ) : ℤ))) • CohomologyEndomorphism₂ D U' σ (φP k.val) D.β -
          B.iC ((-1 : Ql B.p) ^ k.val * (Nat.choose (B.b + 1) k.val : Ql B.p)) • 1) (fun z => ?_) _ ?_
        rotate_left
        · rw [hy]
          refine exists_poly_semi B.iC e esemi _ _ (fun z => ?_) _ (nil_le _ (hx.1.2.1 ⟨i.1, hiR⟩ k))
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, esemi,
            semP k.val (Nat.le_of_lt_succ k.isLt)]
        · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, map_one,
            hactP k.val]
      · refine factorSupport_le_genEigenspaceSum g hg i _ (B.iC ((-1 : Ql B.p) ^ k.val * ringZPow ((Ideal.absNorm i.1.asIdeal : ℕ) : Ql B.p)
            ((k.val * (k.val + 1) / 2 : ℕ) : ℤ)) • CohomologyEndomorphism₂ D U' σ (φP (B.b + 1 + k.val)) D.β -
          B.iC (Nat.choose B.b k.val : Ql B.p) • CohomologyEndomorphism₂ D U' σ (φP (B.b + 1)) D.β) (fun z => ?_) _ ?_
        rotate_left
        · rw [hy]
          refine exists_poly_semi B.iC e esemi _ _ (fun z => ?_) _ (nil_le _ (hx.1.2.2 ⟨i.1, hiR⟩ k))
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, esemi,
            semP (B.b + 1) le_rfl, semM k.val (Nat.le_of_lt_succ k.isLt)]
        · simp only [M, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hactP]
    refine ⟨⊤, fun _ _ _ _ => le_top, .inr ?_⟩
    obtain ⟨v, hv, hov⟩ := hSfin.mem_toFinset.1 i.2
    rcases hv with hv | hv
    · exact ⟨v, ⟨hv, fun h => hiP ⟨v, h, hov⟩⟩, hov⟩
    · exact absurd ⟨v, hv, hov⟩ hiR
  choose L hL hL1 using sel
  let Y : Submodule ℂ (⨂[ℂ] w : hSfin.toFinset, Fix (σw w.1) (Uw w.1)) :=
    { carrier := {y | ∃ x ∈ W, g y = e x}
      zero_mem' := ⟨0, W.zero_mem, by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro a b ⟨x, hx, ha⟩ ⟨x', hx', hb⟩
        exact ⟨x + x', W.add_mem hx hx', by rw [map_add, map_add, ha, hb]⟩
      smul_mem' := by
        rintro z a ⟨x, hx, ha⟩
        exact ⟨B.iC.symm z • x, W.smul_mem _ hx, by rw [map_smul, ha, esemi, RingEquiv.apply_symm_apply]⟩ }
  refine (eq_or_ne W ⊥).imp_right fun hW0 => le_antisymm hW ?_
  have hYr : Y ≤ LinearMap.range (incl L) := by
    rintro y ⟨x, hx, hy⟩
    exact mem_range_incl L y fun i => hL i x (hW hx) y hy
  have hY0 : Y ≠ ⊥ := by
    intro h0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    obtain ⟨y, hy⟩ := preim x (hW hx)
    have : y ∈ Y := ⟨x, hx, hy⟩
    rw [h0, Submodule.mem_bot] at this
    rw [this, map_zero] at hy
    exact hx0 (einj (hy.symm.trans (map_zero e).symm))
  have hirr : ∀ i, Module.finrank ℂ (L i) ≤ 1 ∨ ∀ W' : Submodule ℂ (Fix (σw i.1) (Uw i.1)),
      (∀ T : Module.End ℂ (Fix (σw i.1) (Uw i.1)), (∀ y ∈ Y, upd i T y ∈ Y) → ∀ v ∈ W', T v ∈ W') →
        W' = ⊥ ∨ W' = ⊤ := by
    intro i
    refine (hL1 i).imp_right fun hiS W' hW' => ?_
    have hsub := hLocIrr (LocalCorrespondence.lf i.1) D.N (σw i.1) (Uw i.1) (W'.map (Fix (σw i.1) (Uw i.1)).subtype)
      (hoc i.1).1 (hoc i.1).2 (Submodule.map_subtype_le _ _) ?_
    · refine hsub.imp (fun h => ?_) fun h => ?_
      · exact Submodule.map_injective_of_injective Subtype.val_injective (h.trans (Submodule.map_bot _).symm)
      · exact Submodule.map_injective_of_injective Subtype.val_injective (h.trans (Submodule.map_subtype_top _).symm)
    intro tw Tw hTw v hv hvF
    obtain ⟨⟨v', hv'F⟩, hv', rfl⟩ := hv
    refine ⟨Tw ⟨v', hvF⟩, hW' Tw ?_ ⟨v', hv'F⟩ hv', rfl⟩
    rintro y ⟨x, hx, hy⟩
    obtain ⟨φh, hφh⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw _ hLev (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)
    have e1 : ∀ w', w' ≠ i.1 → comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw) w' = 1 := fun w' h => by
      show (atW D w' (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)).val = 1
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, Units.val_one]
    have e2 : comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw) i.1 = tw.val := by
      show (atW D i.1 (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)).val = tw.val
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
    obtain ⟨hh, a, ha, hhh⟩ := exists_hecke_smul_doubleCoset_indicator (c := c) (W0 := W0) hiS (ArtinGaloisProofs.DoubleCosetLeftReps.loc i.1 D.N tw)
      (fun w' h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h tw)
    have hop := eH hh (ψ hh) (B.iC (a : Ql B.p) • φh) (hψ hh) (hop hP hUw
      (fun w h g' hg' => mem_localLevel_of_tamePlace h1 h hg') hiS _ (fun w' h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h tw) σ hh a ha hhh φh _ hφh
      (fun _ => rfl)) x
    rw [cohomologyEnd_smul, LinearMap.smul_apply, ← hy] at hop
    erw [hEf i _ tw φh Tw e1 e2 hφh hTw y] at hop
    refine ⟨(a : Ql B.p)⁻¹ • cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh)) x, W.smul_mem _ (hstab hh x hx), ?_⟩
    rw [esemi, ← hop, map_inv₀]
    rw [inv_smul_smul₀, factorEnd_eq_map_update]
    · simp only [g, LinearMap.comp_apply]; congr!
    exact (map_ne_zero_iff B.iC B.iC.injective).2 (fun h => ha (Subtype.ext h))
  intro x hx
  obtain ⟨y, hy⟩ := preim x hx
  have : y ∈ LinearMap.range (incl L) := mem_range_incl L y fun i => hL i x hx y hy
  rw [← eq_range_incl ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds L Y hYr hY0 hirr] at this
  obtain ⟨x', hx', hx''⟩ := this
  rwa [einj (hy.symm.trans hx'')]

end ArtinGalois.Fam
