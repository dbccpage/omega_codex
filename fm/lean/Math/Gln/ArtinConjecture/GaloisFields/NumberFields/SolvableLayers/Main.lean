import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableLayers.TotallyRealSubfield

set_option autoImplicit false
open NumberField
open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10 DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem stitch (h6 : WeakBaseChangeSatakeOfRep) (h1 : KFacts) (h4 : LayersL) : ArtinGalois.BNodes31.MainExistenceQuadraticExtension := by
  unfold ArtinGalois.BNodes31.MainExistenceQuadraticExtension
  intro k0 hB01 hB02 hFF hDE hI3 hI3i hCh hSR hLE hCl hIB hLS L0 K0 hL0 hK0 hLay P
  have hfd1 := L1_fd L0 hL0
  obtain ⟨l3, hl3, hu3, hs3⟩ := exists_l3 (L0 ⊔ cubeRootTwoSplittingField) (L1_stable L0 hL0)
  have hL3 : ArtinGalois.BNodes31.IsAdjoinSqrtPrime (d1L L0 hL0 l3) := hasL3_A L0 hL0 l3 hl3 hu3 hs3
  obtain ⟨d2, hd2S⟩ := hDE.1 (d1L L0 hL0 l3) (P.filter Nat.Prime) (fun l hl => (Finset.mem_filter.1 hl).2)
  have hcm : IsCMField d2.k := (h1 _ d2).1
  have hnf : NumberField ↥(K0 ⊔ d2.k') := nf_sup K0 L0 hL0 hK0 d2.k'
  have hS := setting h1 d2 L0 K0 hL0 hK0
  obtain ⟨d1', hL', hQ', hSol', hL3'⟩ := exists_datum_totallyReal_subfield L0 K0 hL0 hK0 hLay l3 hl3 hu3 hs3
  refine ⟨d2.k, d2.k', inferInstance, hcm, inferInstance, hnf, hS, hIB _ d2, (h1 _ d2).2.1, (h1 _ d2).2.2, ?_, ?_⟩
  · intro l hl hlp
    apply split_of _ l
    exact (hCl _ d2).1 l (Finset.mem_insert_of_mem (by rw [hd2S]; exact Finset.mem_filter.2 ⟨hl, hlp⟩))
  · intro N₀
    obtain ⟨p, hpN, hpF, d3, hEmb⟩ := hI3 hI3i hCh (d1L L0 hL0 l3) d2 N₀
    refine ⟨p, hpN.le, hpF.out, fun g₀ => ?_⟩
    have hp2 : 1 ≤ p ^ 2 - 1 := by
      have := d3.ge7
      have : 49 ≤ p ^ 2 := by nlinarith
      omega
    set κ := (p ^ 2 - 1) * (g₀ + k0 p + 1) with hκ
    have hκge : g₀ + k0 p + 1 ≤ κ := by
      rw [hκ]; exact Nat.le_mul_of_pos_left _ hp2
    have hκpos : 0 < κ := by omega
    have hdvd : p ^ 2 - 1 ∣ κ := dvd_mul_right _ _
    obtain ⟨Tw, hTN, hTl, δ, hδ, e0, hcnt⟩ := hB02 p (d1L L0 hL0 l3) d2 d3 κ hκpos hdvd
    refine ⟨Tw, hTN, ?_, δ, hδ, ?_⟩
    · have hb : 1 ≤ d3.b := by have := d3.hb; have := d3.ge7; omega
      have := gap_ge Tw.toTower d3.b κ hb hκpos hTl
      exact le_trans (by omega) this
    · have hsub : ∀ e, {t ∈ Tw.Floor e | ∃ f, Tw.Member e t f ∧ ∃ r : Rep p f.n,
          Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1 f r} ⊆
          {t ∈ Tw.Floor e | ArtinGalois.FieldTowers.WeakBCDat (hS.le1.trans hS.le2) t ∧
            ∀ (M : Fld) [NumberField M] (hM : d2.k ≤ M), ArtinGalois.FieldTowers.ALayer d2.k' (L0 ⊔ d2.k') M →
              ArtinGalois.FieldTowers.WeakBCDat hM t} := by
        intro e t ⟨ht, f, hm, r, hlk⟩
        let d4 : I4 d3 := ⟨κ, hκpos, hdvd, hcm, f, r, hlk⟩
        have hk0 : k0 p ≤ d4.κ := by show k0 p ≤ κ; omega
        refine ⟨ht, ?_, ?_⟩
        · have hnf2 : NumberField ↥(K0 ⊔ (tr2 hL' d2).k') := hnf
          obtain ⟨S, hSm⟩ := hB01 p d1' (tr2 hL' d2) (tr3 hL' d3) (tr4 hL' d4) K0 hL3' hk0 hEmb hQ' hSol'
          exact h6 hSR hLE hLS p d1' (tr2 hL' d2) (tr3 hL' d3) (tr4 hL' d4) (K0 ⊔ d2.k')
            (hS.le1.trans hS.le2) S hSm Tw e t hm
        · intro M _ hkM hM
          obtain ⟨K0', hK', hIsGenusZeroSolution⟩ := h4 (d1L L0 hL0 l3) d2 L0 l3 hL0 rfl (hCl _ d2) M hM
          have hnf' : NumberField ↥(K0' ⊔ d2.k') := hK' ▸ inferInstance
          obtain ⟨S, hSm⟩ := hB01 p (d1L L0 hL0 l3) d2 d3 d4 K0' hL3 hk0 hEmb bot_le hIsGenusZeroSolution
          have := h6 hSR hLE hLS p (d1L L0 hL0 l3) d2 d3 d4 (K0' ⊔ d2.k')
            ((k_le d2).trans le_sup_right) S hSm Tw e t hm
          exact weakBaseChangeData_congr hK' _ _ t this
      refine e_choice e0 _ (fun e he => ?_)
      refine (hcnt e he).trans ?_
      have hfin := hFF d2.k Tw e
      exact_mod_cast Set.ncard_le_ncard (hsub e) (hfin.subset (fun t ht => ht.1))

end ArtinGaloisProofs.SolvableLayerTower

theorem ArtinGalois.BNodes32.mainExistenceOfLayers_holds : ArtinGalois.BNodes32.MainExistenceOfLayers := by
  unfold ArtinGalois.BNodes32.MainExistenceOfLayers
  exact ArtinGaloisProofs.SolvableLayerTower.stitch
