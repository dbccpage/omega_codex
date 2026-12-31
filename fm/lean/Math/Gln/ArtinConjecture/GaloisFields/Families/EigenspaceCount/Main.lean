import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.ProductOfLocalDimensions
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalFactors
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.Vanishing
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.StandardCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

theorem countOpsN4_holds : ArtinGalois.Fam.CountOpsN4 := by
  intro hOrdinaryLocalLineOrZero hTwoBlockLocalLineOrZero hBr hWt hSm hGT hP2 h42 h43 hGI hFl hI hLLC hCmp hInt hGK
  intro B D c W0 hyp226 hNS n χ f φ hfin hm hLev hcusp hSph hEv πU hπ
  have hφ : IsAlmostSphericalCuspForm φ := ⟨hcusp, hSph⟩
  have hlam : lamOf χ = basic D := lamOf_basic hm
  have hN : 0 < D.N := ArtinGaloisProofs.f2_21pt.N_pos D
  obtain ⟨F, hn, hF, -, hwt, hh, -, σ1, hl1F, hl1⟩ := exists_form (D := D) hI hN hφ
  obtain ⟨N', hN', ψF, hcF⟩ := F
  dsimp only at hn
  subst hn
  obtain ⟨m, σ, hσ⟩ := exists_sig W0
  obtain ⟨a0, hA0⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hEv
  obtain ⟨a1, hA1⟩ := hCmp B D c W0 hyp226 hNS n χ f φ hfin hm hLev hcusp hSph hEv πU hπ
  obtain ⟨a2, hA2⟩ := hTwoBlockLocalLineOrZero h43 hGI hGT hI hLLC hGK B D c hyp226 hNS n χ f φ hfin hm hLev hcusp hSph hEv
  obtain ⟨a3, hA3⟩ : ∃ a3 : ℕ, ∀ (_ : HasWt (basic D) φ) cc, a3 ≤ cc → _ := by
    by_cases hw : HasWt (basic D) φ
    · obtain ⟨a3, h3⟩ := hOrdinaryLocalLineOrZero h42 hGI hGT hI hLLC hInt hGK B D c hyp226 hNS n χ f φ hfin hm hLev hcusp hSph hEv hw πU hπ
      exact ⟨a3, fun _ => h3⟩
    · exact ⟨0, fun h => absurd h hw⟩
  refine ⟨max (max a0 a1) (max a2 a3), fun cc hge o => ?_⟩
  obtain ⟨hcc, hmul⟩ := hA0 cc (by omega)
  obtain ⟨U', Uw, hP, hUw, hcoh⟩ := hA1 cc (by omega) o (Fin m → ℂ) σ hσ
  choose e hinj he hrange eT eU eR using hcoh
  have hL := lev_of hyp226 hfin hEv.1 hcc hP hUw
  have zlow : ∀ i, (i < D.β ∨ ¬ HasWt (basic D) φ) → Module.finrank (Ql B.p) (UnitPartEigenspace o i) = 0 := fun i hi =>
    zero_below o e hinj he eT (F := ⟨_, hN', ψF, hcF⟩) (hn := rfl) hF hh hwt hσ hφ hEv hL (hP2 D) hBr hWt hi
  have hwtF : IsForm n χ φ → HasWt (basic D) φ := fun h => hlam ▸ h.2.2.1
  have hsatF : IsForm n χ φ → ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∃ a, SatAt w φ a := fun h w hw => by
    obtain ⟨-, ψ, hψ, h0, a, ha⟩ := h.2.2.2.1 w hw
    exact ⟨a, ψ, hψ, h0, ha⟩
  have hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal := fun w => ArtinGaloisProofs.LevelGaloisStability.p_mem w.2
  have main : HasWt (basic D) φ → (∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∃ a, SatAt w φ a) →
      ∀ σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N, (∀ w, ArtinGalois.Aut.Loc w φ (σw w)) →
      ∃ L : LocOps D n σw Uw πU,
        Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = ∏ w ∈ hL.2.1.toFinset, fac f cc σw Uw L hp w := by
    intro hw hs σw hl
    obtain ⟨L⟩ := exists_locOps (σw := σw) hL.2.2.2.1 hπ
    have hsat : ∀ w ∉ {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}, RamanujanSelberg.Sat w ψF (chosenSatakeParameter₂ φ w) := fun w h => hh w _ (chosenSatakeParameter_spec (hs w h))
    obtain ⟨e2, he2⟩ := ((hP2 D).2 (basic D) σ hσ U' Uw _ ⟨_, hN', ψF, hcF⟩ (chosenSatakeParameter₂ φ) rfl hL.2.1 hL hF hsat).2.2 σw
      (fun w => loc_back hφ ⟨hcF, hF⟩ hh (hl w)) ((hwt _).2 hw)
    refine ⟨L, ?_⟩
    rw [count_eq o hcc hπ hp hL.2.1 (fun w => Iff.rfl) hL hUw hmul (A := chosenSatakeParameter₂ φ)
      (fun w h k h0 hk => ev_chosenSatakeParameter hEv w (hs w.1 h) k h0 hk)
      (hFl _ _ φ Uw σw hcusp hSph hl (fun w => (hL.2.2.2.1 w).1) hP.2).2 L (e D.β) (hinj _) (he _) (hrange _) (eT _)
      (eU _) (eR _) e2 he2]
    exact Finset.prod_coe_sort _ (fun w => fac f cc σw Uw L hp w)
  refine ⟨fun hform => ⟨fun i hi => zlow i (Or.inl hi), fun d hd => ?_⟩, fun hnf i hi => ?_⟩
  · obtain ⟨σw, hl, hd⟩ := hd
    obtain ⟨L, hL'⟩ := main (hwtF hform) (hsatF hform) σw hl
    rw [hL', hd, finprod_cond_eq_prod_of_cond_iff (t := hL.2.1.toFinset.filter fun w => D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)
      _ (fun {w} _ => ⟨fun h => Finset.mem_filter.2 ⟨hL.2.1.mem_toFinset.2
        (by obtain ⟨v, hv, hov⟩ := h; exact ⟨v, Or.inl hv.1, hov⟩), h⟩, fun h => (Finset.mem_filter.1 h).2⟩),
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun w hw => ?_
    rcases bad_cases (hL.2.1.mem_toFinset.1 hw) with h | h | h
    · rw [if_neg fun h' => (not_mem_of_mem_tamePlaces (n := n) h').1 h, fac_P L hp h]
      exact (hA3 (hwtF hform) cc (by omega) ⟨w, h⟩ (hp ⟨w, h⟩) (σw w) (hl w) (Uw w) (hUw w) _ _ (L.hU ⟨w, h⟩).1
        (L.hU ⟨w, h⟩).2).1 fun v hv => hform.2.2.2.2.2.1 v w hv
    · rw [if_neg fun h' => (not_mem_of_mem_tamePlaces (n := n) h').2 h, fac_R L hp h]
      have hn0 : n ≠ 0 := fun e => by obtain ⟨v, hv, -⟩ := h; simp [Datum.AuxiliaryPlaceSet₂, e] at hv
      exact (hA2 cc (by omega) ⟨w, h⟩ (L.jR ⟨w, h⟩) hn0 (L.hj ⟨w, h⟩) (σw w) (hl w) (Uw w) (hUw w) (L.emb _) (L.hemb _)
        (L.P ⟨w, h⟩) (L.M ⟨w, h⟩) (L.tP ⟨w, h⟩) (L.tM ⟨w, h⟩) (fun k _ => L.hP _ k) (fun k _ => L.hM _ k)).1
        (hform.2.2.2.2.2.2 _ w hn0 (L.hj ⟨w, h⟩))
    · rw [if_pos h, localFactor_eq_finrank_tamePlace L hp hcc hUw hmul h]
  · rcases lt_or_eq_of_le hi with hi | rfl
    · exact zlow i (Or.inl hi)
    by_cases hw : HasWt (basic D) φ
    swap
    · exact zlow _ (Or.inr hw)
    by_cases hs : ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∃ a, SatAt w φ a
    swap
    · simp only [not_forall] at hs
      obtain ⟨v, hv, hv'⟩ := hs
      exact zero_ram o e hinj he eT (F := ⟨_, hN', ψF, hcF⟩) (hn := rfl) hF hh hwt hσ hφ hEv hL (hP2 D) hw hl1 hl1F hv hv'
    obtain ⟨L, hL'⟩ := main hw hs σ1 hl1
    rw [hL']
    by_contra h0
    have hne := Finset.prod_ne_zero_iff.1 h0
    have hbad : ∀ {Z : Set (RamanujanSelberg.Pl D.F)} {w}, Z ⊆ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n → D.LiesAbovePlaceSet₂ Z w → fac f cc σ1 Uw L hp w ≠ 0 :=
      fun hZ ⟨v, hv, hov⟩ => hne _ (hL.2.1.mem_toFinset.2 ⟨v, hZ hv, hov⟩)
    refine hnf ⟨hcusp, hLev, hlam.symm ▸ hw, fun w hb => ?_, ?_, fun v w hov => ?_, fun i w hn0 hov => ?_⟩
    · obtain ⟨a, ψ, hψ, hψ0, ha⟩ := hs w hb
      exact ⟨hSph, ψ, hψ, hψ0, a, ha⟩
    · obtain ⟨ψ, hψ, hψ0, hfix⟩ := common_fixed hSm hN hφ hl1
        (hL.2.1.toFinset.filter fun w => D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) fun w hw => by
          obtain ⟨-, h⟩ := Finset.mem_filter.1 hw
          have := hbad (fun v hv => Or.inl hv.1) h
          rw [localFactor_eq_finrank_tamePlace L hp hcc hUw hmul h] at this
          obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
            (p := FixedVectorsOfSet (σ1 w) (Ucg (D := D) w)) fun e => this (by rw [e]; exact finrank_bot _ _)
          refine ⟨y, hy0, fun k hk => ?_⟩
          simp only [FixedVectorsOfSet, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy
          exact hy k hk
      exact ⟨ψ, hψ, hψ0, fun w h => hfix w (Finset.mem_filter.2 ⟨hL.2.1.mem_toFinset.2
        (by obtain ⟨v, hv, hov⟩ := h; exact ⟨v, Or.inl hv.1, hov⟩), h⟩)⟩
    · have h : D.LiesAbovePlaceSet₂ D.P w := ⟨v.1, v.2, hov⟩
      by_contra hno
      have := hbad (fun v hv => Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)) h
      rw [fac_P L hp h] at this
      exact this (by
        rw [(hA3 hw cc (by omega) ⟨w, h⟩ (hp ⟨w, h⟩) (σ1 w) (hl1 w) (Uw w) (hUw w) _ _ (L.hU ⟨w, h⟩).1
          (L.hU ⟨w, h⟩).2).2 fun hall => hno (hall v hov)]
        exact finrank_bot _ _)
    · have h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := ⟨D.q i n, by simp [Datum.AuxiliaryPlaceSet₂, hn0], hov⟩
      obtain rfl : i = L.jR ⟨w, h⟩ :=
        congrArg Prod.fst (D.hq (a₁ := (i, n)) (a₂ := (L.jR ⟨w, h⟩, n)) (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov (L.hj ⟨w, h⟩)))
      by_contra hno
      have := hbad Set.subset_union_right h
      rw [fac_R L hp h] at this
      exact this (by
        rw [(hA2 cc (by omega) ⟨w, h⟩ (L.jR ⟨w, h⟩) hn0 (L.hj ⟨w, h⟩) (σ1 w) (hl1 w) (Uw w) (hUw w) (L.emb _) (L.hemb _)
          (L.P ⟨w, h⟩) (L.M ⟨w, h⟩) (L.tP ⟨w, h⟩) (L.tM ⟨w, h⟩) (fun k _ => L.hP _ k) (fun k _ => L.hM _ k)).2 hno]
        exact finrank_bot _ _)

end ArtinGalois.Fam
