import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.SelectedLine
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.LocalToGlobalScalar
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.SelectedPart
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.Main
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SelectedClassScalars
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums
open DworkFamily.St (Ql)

theorem frame_to {x : LocalCorrespondence.LF} {m N : ℕ} (h : N = m) (σ : LocalCorrespondence.Irr x m) :
    ∃ σ' : LocalCorrespondence.Irr x N, h ▸ σ' = σ ∧ ∀ σ0 : LocalCorrespondence.Irr x N, (h ▸ σ0 = σ → σ' = σ0) ∧ (IsThTw (h ▸ σ0) σ → IsThTw σ0 σ') := by
  subst h
  exact ⟨σ, rfl, fun σ0 => ⟨fun e => e.symm, fun e => e⟩⟩

end ArtinGaloisProofs.SelectedClassScalars

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums in
theorem ArtinGalois.Fam.selectedGlobalOfComparison_holds : ArtinGalois.Fam.SelectedGlobalOfComparison := by
  unfold ArtinGalois.Fam.SelectedGlobalOfComparison ArtinGalois.Fam.SelectedVectorEigenvaluesGlobal
  intro hCmp hGK hP2 h43 hGI hGT hI hLLC
  intro B D c W0 hyp226 hNS n χ f φ hn hfin hform hEv i w hov hR ar ε r hIsL ext Φ U he hΦ hBl σR hLoc hgen hq πU hπ
  have hm0 : ∀ τ, χ.m τ = 0 := fun τ => ArtinGaloisProofs.f7_71.m_zero χ hfin τ
  obtain ⟨m, σ, hσ⟩ := exists_sig W0
  obtain ⟨a0, hA0⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hEv
  obtain ⟨a1, hA1⟩ := hCmp B D c W0 hyp226 hNS n χ f hfin hm0 hform.2.1 hEv.1 πU hπ
  refine ⟨max a0 a1, fun cc hge o => ?_⟩
  obtain ⟨hcc, hmul⟩ := hA0 cc (by omega)
  obtain ⟨U', Uw, hP, hUw, hcoh⟩ := (hA1 cc (by omega) o (Fin m → ℂ) σ hσ)
  obtain ⟨Em, hE⟩ := hcoh
  obtain ⟨hinj, he', hrange, eT, eU, eR, -⟩ := hE.1 D.β
  have hL := lev_of hyp226 hfin hEv.1 hcc hP hUw
  have hcusp := hform.1
  have hSph : ArtinGalois.Aut.Sph φ := ArtinGaloisProofs.F8F_rec.sph_of_form hform
  have hφ : IsAlmostSphericalCuspForm φ := ⟨hcusp, hSph⟩
  have hN : 0 < D.N := ArtinGaloisProofs.f2_21pt.N_pos D
  obtain ⟨F, hnF, hF, -, hwt, hh, -, σ1, hl1F, hl1⟩ := exists_form (D := D) hI hN hφ
  obtain ⟨N', hN', ψF, hcF⟩ := F
  dsimp only at hnF
  subst hnF
  obtain ⟨hNb, σ0, hσ0, hl, hnl⟩ := hLoc
  obtain ⟨σ', hσ', hto⟩ := ArtinGaloisProofs.SelectedClassScalars.frame_to hNb σR
  have h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ0 := fun h => (hto σ0).1 (hl h)
  have h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ0 σ' := fun h => (hto σ0).2 (hnl h)
  obtain ⟨fe, hfe⟩ : ∃ fe : σ'.V ≃ₗ[ℂ] σ0.V, ∀ g v, fe (σ'.π g v) = σ0.π (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th w g) (fe v) := by
    by_cases hs : Str D w
    · obtain rfl := h1 ((ArtinGaloisProofs.SelectedPartAuxiliaryPlace.str_iff hov).1 hs)
      exact ⟨LinearEquiv.refl ℂ _, fun g v => by simp [ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th, hs]⟩
    · obtain ⟨fe, hfe⟩ := h2 fun h => hs ((ArtinGaloisProofs.SelectedPartAuxiliaryPlace.str_iff hov).2 h)
      refine ⟨fe, fun g v => ?_⟩
      rw [hfe g v, show ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th w g = inverseTransposeHom₄ g by simp [ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th, hs]]
  let σw : ∀ v : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf v) _ := Function.update σ1 w σ0
  have hσww : σw w = σ0 := Function.update_self _ _ _
  have hlw : ∀ v, ArtinGalois.Aut.Loc v φ (σw v) := fun v => by
    by_cases h : v = w
    · subst h
      rw [hσww]
      exact hσ0
    · rw [show σw v = σ1 v from Function.update_of_ne h _ _]
      exact hl1 v
  obtain ⟨L⟩ := exists_locOps (σw := σw) hL.2.2.2.1 hπ
  have hs : ∀ v, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v → ∃ a, SatAt v φ a := fun v hv => by
    obtain ⟨-, ψ, hψ, h0, a, ha⟩ := hform.2.2.2.1 v hv
    exact ⟨a, ψ, hψ, h0, ha⟩
  have hw : HasWt (basic D) φ := lamOf_basic hm0 ▸ hform.2.2.1
  have hsat : ∀ v ∉ {v | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) v}, RamanujanSelberg.Sat v ψF (chosenSatakeParameter₂ φ v) := fun v h => hh v _ (chosenSatakeParameter_spec (hs v h))
  obtain ⟨e2, he2⟩ := ((hP2 D).2 (basic D) σ hσ U' Uw _ ⟨_, hN', ψF, hcF⟩ (chosenSatakeParameter₂ φ) rfl hL.2.1 hL hF hsat).2.2 σw
    (fun v => loc_back hφ ⟨hcF, hF⟩ hh (hlw v)) ((hwt _).2 hw)
  have hp : ∀ v : {v : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P v}, (B.p : 𝓞 D.K) ∈ v.1.asIdeal := fun v => ArtinGaloisProofs.LevelGaloisStability.p_mem v.2
  obtain ⟨hP0, hM0⟩ := ArtinGaloisProofs.SelectedClassScalars.global_scalar_of_local_scalar o hcc hπ hp hL.2.1 (fun v => Iff.rfl) hL hUw hmul (A := chosenSatakeParameter₂ φ)
    (fun v h k h0 hk => ev_chosenSatakeParameter hEv v (hs v.1 h) k h0 hk)
    (fun v => ArtinGaloisProofs.FlathLocalFixedLines.fd_fix (σw v) (Uw v) (hL.2.2.2.1 v).1) L (Em D.β) hinj he' hrange eT eU eR e2 he2 ⟨w, hR⟩
  have hji : i = L.jR ⟨w, hR⟩ := ArtinGaloisProofs.SelectedPartAuxiliaryPlace.i_unique (L.hj ⟨w, hR⟩) hov
  subst hji
  have hu : ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q (L.jR ⟨w, hR⟩) n)) (LocalCorrespondence.lf w), e.Over →
      e.f (D.unif (L.jR ⟨w, hR⟩) n) = L.emb ⟨w, hR⟩ (D.unif (L.jR ⟨w, hR⟩) n) := fun e he =>
    ((ArtinGalois.Fam.eUnif_holds B D _ n w hov).2 e.f (L.emb ⟨w, hR⟩) (fun x => he x) (L.hemb ⟨w, hR⟩)).2
  let π : (w.adicCompletion D.K)ˣ := ar (LocalCorrespondence.lf w) Φ
  have hπe : (π : w.adicCompletion D.K) = L.emb ⟨w, hR⟩ (D.unif (L.jR ⟨w, hR⟩) n) := hΦ.trans (hu ext he)
  obtain ⟨e0, he0, -, -, hnorm⟩ := ArtinGaloisProofs.F8_blocks.ext_data hLLC hov
  have hvE : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ) := by
    rw [hπe, ← hu e0 he0]
    have hnu := SymplecticTransfer.norm_of_val _ (D.hunif (L.jR ⟨w, hR⟩) n)
    have hqq : SymplecticTransfer.qv (D.q (L.jR ⟨w, hR⟩) n) = SymplecticTransfer.qv w :=
      congrArg (fun q : ℕ => (q : ℝ)) (ArtinGaloisProofs.a5_l5s.q_eq e0 (ArtinGaloisProofs.F8_blocks.deg_one hov e0 he0))
    have h0 : e0.f (D.unif (L.jR ⟨w, hR⟩) n) ≠ 0 := fun h => by
      have h' : Valued.v (D.unif (L.jR ⟨w, hR⟩) n) = 0 := by
        rw [e0.f.injective (h.trans (map_zero e0.f).symm)]; exact map_zero _
      exact WithZero.exp_ne_zero ((D.hunif _ n).symm.trans h')
    obtain ⟨k, hk, hkn⟩ := ArtinGaloisProofs.F8_blocks.v_exp h0
    rw [hnorm] at hkn
    have hk1 : k = -1 := by
      refine (zpow_right_inj₀ (by linarith [SymplecticTransfer.one_lt_residueCard₇ w]) (SymplecticTransfer.one_lt_residueCard₇ w).ne').1 ?_
      rw [← hkn, ← hqq]; exact hnu
    rw [← hk1]; exact hk
  have hdeg : LocalCorrespondence.LF.deg Φ = -1 := by
    obtain ⟨k, hk, hkn⟩ := ArtinGaloisProofs.F8_blocks.v_exp (Units.ne_zero π)
    have hk1 : k = -1 := WithZero.exp_injective (hk.symm.trans hvE)
    subst hk1
    exact ArtinGaloisProofs.F8_blocks.deg_eq_of_norm_artin hIsL.1 Φ hkn
  have hBlk : Blk χ (L.jR ⟨w, hR⟩) n w φ := hform.2.2.2.2.2.2 _ w hn hov
  have hC3 := (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.c3_iff hov hvE hLLC hI hGK hEv hφ hσ0 h1 h2 (fun e he => (hu e he).trans hπe.symm)).1 hBlk
    ar ε r hIsL Φ hdeg rfl
  have hchi := ArtinGaloisProofs.SelectedPartAuxiliaryPlace.residualNebentypusCharacter_isChi (f := f) hov hvE
  obtain ⟨v, cp, cm, hv, hv0, hev, hcP, hcM⟩ := ArtinGaloisProofs.SelectedClassScalars.hecke_scalar_on_selected_line h43 ArtinGaloisProofs.F8_blocks.p_ne_two B.iC hIsL hNb σ' σR hσ'
    hgen hq π _ hchi Φ rfl hC3
  refine ⟨_, v, cp, cm, hchi, hv, hv0, hev, ?_⟩
  have hP' : ∀ k ≤ B.b + 1, (L.tP ⟨w, hR⟩ k).val = Matrix.diagonal (fun a => if a.val < k then
      (if Str D w then (π : w.adicCompletion D.K) else (π : w.adicCompletion D.K)⁻¹) else 1) ∧
      ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w) (Uw w) (L.tP ⟨w, hR⟩ k) (L.P ⟨w, hR⟩ k) := fun k _ => by
    rw [hπe]; exact L.hP ⟨w, hR⟩ k
  have hM' : ∀ k ≤ B.b, (L.tM ⟨w, hR⟩ k).val = Matrix.diagonal (fun a => if a.val < B.b + 1 + k then
      (if Str D w then (π : w.adicCompletion D.K) else (π : w.adicCompletion D.K)⁻¹) else 1) ∧
      ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w) (Uw w) (L.tM ⟨w, hR⟩ k) (L.M ⟨w, hR⟩ k) := fun k _ => by
    rw [hπe]; exact L.hM ⟨w, hR⟩ k
  obtain ⟨fe', hfe'⟩ : ∃ fe' : σ'.V ≃ₗ[ℂ] (σw w).V, ∀ g v, fe' (σ'.π g v) = (σw w).π (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th w g) (fe' v) := by
    rw [hσww]
    exact ⟨fe, hfe⟩
  obtain ⟨hX, hj⟩ := ArtinGaloisProofs.SelectedPartAuxiliaryPlace.local_X hEv hcc hmul hn hov hvE (σw w) σ' fe' hfe' (Uw w) (hUw w)
    (L.P ⟨w, hR⟩) (L.M ⟨w, hR⟩) (L.tP ⟨w, hR⟩) (L.tM ⟨w, hR⟩) hP' hM' (Ideal.absNorm w.asIdeal)
  have hsel : ∀ x ∈ ArtinGaloisProofs.SelectedClassScalars.localSelectedPart f cc L hp w, ∃ u ∈ ArtinGaloisProofs.SelectedPartAuxiliaryPlace.Cut B.iC (LocalCorrespondence.lf w).q B.b
      (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.EigenspaceHeckeOperator σ' (B.b + 1) hchi le_rfl), ArtinGaloisProofs.SelectedPartAuxiliaryPlace.eigenspaceToFixedVectors hov hvE (σw w) σ' fe' (Uw w) u = x := by
    intro x hx
    simp only [ArtinGaloisProofs.SelectedClassScalars.localSelectedPart, Submodule.mem_inf, Submodule.mem_iInf] at hx
    refine hX.le (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hx.1, ?_⟩, ?_⟩, ?_⟩)
    · exact hx.2 (Sum.inr (⟨hR⟩, Sum.inl ()))
    · exact Submodule.mem_iInf _ |>.2 fun j => hx.2 (Sum.inr (⟨hR⟩, Sum.inr (Sum.inl j)))
    · exact Submodule.mem_iInf _ |>.2 fun j => hx.2 (Sum.inr (⟨hR⟩, Sum.inr (Sum.inr j)))
  have hjv := ArtinGaloisProofs.SelectedPartAuxiliaryPlace.coe_jmap_apply hEv hcc hmul hn hov hvE (σw w) σ' fe' hfe' (Uw w) (hUw w)
  refine ⟨fun j hj' u hu' => hP0 j hj' (cp j) (fun x hx => ?_) u hu',
    fun j hj' u hu' => hM0 j hj' _ (fun x hx => ?_) u hu'⟩
  · obtain ⟨y, hy, rfl⟩ := hsel x hx
    rw [← map_smul, ← hcP j hj' y hy]
    exact ArtinGaloisProofs.SelectedPartAuxiliaryPlace.hk_eq hEv hcc hmul hn hov hvE (σw w) σ' fe' hfe' (Uw w) (hUw w)
      (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th_diag (hP' j hj').1) (hP' j hj').2 y
  · obtain ⟨y, hy, rfl⟩ := hsel x hx
    rw [← map_smul, ← hcM j hj' y hy]
    exact ArtinGaloisProofs.SelectedPartAuxiliaryPlace.hk_eq hEv hcc hmul hn hov hvE (σw w) σ' fe' hfe' (Uw w) (hUw w)
      (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.th_diag (hM' j hj').1) (hM' j hj').2 y
