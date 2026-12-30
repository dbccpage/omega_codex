import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.UltrafilterShift
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.NebentypusUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterRestrictions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.WeakOfBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShiftedDatumTransfer
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.ShiftedDatumTransfer
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

variable {B : Base}

theorem familyThroughAnchor_exists_anchorPoint [CanP] (up : Up) (af : FamilyThroughAnchorTheorems) {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) : ∃ y, 𝓕.LiesOverAnchor y := by
  obtain ⟨H, C, rfl, h0, -⟩ := up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, hgood, -, -, -, hlift, -⟩ := (af B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨x, hx, -⟩ := hlift (Ql B.p) 𝓕.x0 hgood
  exact ⟨x, hx⟩

theorem not_in_S'' {D D' : Datum B} (hF : D.F ≤ D'.F) (S : Finset (RamanujanSelberg.Pl D.F))
    (S'' : Finset (RamanujanSelberg.Pl D'.F)) (hin : ∀ v' ∈ S'', v' ∈ D'.S0 ∨ ∃ v ∈ S, PlaceLiesAbove v' v) {w' : RamanujanSelberg.Pl D'.K} {w : RamanujanSelberg.Pl D.K}
    (ho : PlaceLiesAbove w' w) (h1 : ¬ D'.LiesAbovePlaceSet₂ ↑D'.S0 w') (h2 : ¬ D.LiesAbovePlaceSet₂ ↑S w) : ¬ D'.LiesAbovePlaceSet₂ ↑S'' w' := by
  rintro ⟨v', hv', hov'⟩
  rcases hin v' hv' with h0 | ⟨v, hv, hvv⟩
  · exact h1 ⟨v', h0, hov'⟩
  · have e1 : PlaceLiesAbove w' v := ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_over_trans₃ hF hvv hov'
    obtain ⟨v1, f1, hv1⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.exists_liesOverWithResidueDegree D.hFK w
    have e2 : PlaceLiesAbove w' v1 := ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_over_trans₃ D.hFK hv1.1 ho
    have e3 := ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_below_unique₂ (le_trans hF D'.hFK) e1 e2
    subst e3
    exact h2 ⟨v, hv, hv1.1⟩

set_option maxHeartbeats 800000 in
theorem join (hK : FamilyAtLargerSetComparison) : ArtinGalois.Fam.CyclicDescentHeckeAlgebra.PBr := by
  unfold ArtinGalois.Fam.CyclicDescentHeckeAlgebra.PBr
  intro _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ ht0 hspl hf g Q hg hQ hQa hgQ S h hq hS hμf χ' x' φ'
    hanc' happ' hQx hx'O hint φ hinv hbc hunr nn hnn hok hanc hnnS 𝔊1 hcan 𝓕
  obtain ⟨hUp, hI, -, -, -, hAF, -, -, -, -, h91, -⟩ := id hH
  obtain ⟨S'', σ, h'', hab, hin, hσ, hle, hσe, hq''⟩ := ultrafilter_shift_modification_holds B D D' S
  have hyp458 := 𝓕'.ok
  have hfullLevelValid := shiftedDatum_ok hyp458.1 S'' h'' σ hσ hle hq''
  have hU'' := ultrafilterShift_holds hI B D' χ' φ' hyp458.1 hanc' S'' h'' σ hσ hle hq''
  let L1 := mv (up Y.L S h hq nn hnn) S'' h'' σ hσ hle hq'' hσe
  have hs0 : ContainsBadPlacesAbove (D.lev S h hq nn hnn) (sq D' S'' h'' σ hσ hle hq'') := fun v' v ho hv => hab v' v ho hv
  have hform := hanc'.2.1.1
  have hunr'' : ∀ w, ¬ (sq D' S'' h'' σ hσ hle hq'').LiesAbovePlaceSet₂ (sq D' S'' h'' σ hσ hle hq'').S0 w → ArtinGalois.Aut.Unr w φ' :=
    fun w hw => hform.2.2.2.1 w (ArtinGaloisProofs.UnramifiedAnchorFamily.not_in_union_Rn_zero (D := D') fun ⟨v, hv, ho⟩ => hw ⟨v, h'' hv, ho⟩)
  obtain ⟨𝔊'', hcan''⟩ := hUp.ex B (sq D' S'' h'' σ hσ hle hq'') c hfullLevelValid
  have H91 := h91 B (D.lev S h hq nn hnn) c 𝔊1 φ 𝓕 (sq D' S'' h'' σ hσ hle hq'') L1 hs0 hfullLevelValid hyp458.2 φ' hbc hU''
    hunr'' hanc'.2.2.2.2.1
  obtain ⟨⟨𝓕'', hμ''⟩, hfu⟩ := H91.2 𝔊'' hcan''
  obtain ⟨f1, hf1, -⟩ := hfu 𝓕'' hμ''
  obtain ⟨χ'', hμχ'', hancχ''⟩ := H91.1
  let χr : Arith D' := ⟨χ''.μ, χ''.δ, χ''.cμ, χ''.cδ, χ''.fδ, χ''.χ, χ''.fχ, χ''.m, χ''.m0, χ''.eq⟩
  have hform'' := hancχ''.2.1.1
  have hsph : ArtinGalois.Aut.Sph φ' := ArtinGaloisProofs.F8F_rec.sph_of_form (D := D') hform
  have huniq : ∀ g, χr.μ g = χ'.μ g := mu_eq_of (D := D') hancχ''.2.2.1 hanc'.2.2.1
    (chi_eq hI A' hform.1 hsph (fun v w ho => hform''.2.2.2.2.2.1 v w ho) (fun v w ho => hform.2.2.2.2.2.1 v w ho))
  have hμ' : ∀ g, 𝓕''.χ0.μ g = χ'.μ g := fun g => (hμ'' g).trans ((hμχ'' g).symm.trans (huniq g))
  obtain ⟨E, hEs, hEH, hEx, h0, hh0, hEA⟩ := hK hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ ht0 hspl hf g Q
    hg hQ hQa hgQ S h hq hS hμf χ' x' φ' hanc' happ' hQx hx'O S'' h'' σ hσ hle hq'' hσe hfullLevelValid hU'' 𝔊'' hcan'' 𝓕'' hμ'
  obtain ⟨⟨hf1s, hf1H⟩, hf1A, hyp401, hb, hbx, hbA⟩ := hf1
  obtain ⟨y0, hy0⟩ := familyThroughAnchor_exists_anchorPoint hUp hAF 𝓕
  have hy0' := hyp401 y0 hy0
  have hx' : (y0.comp f1).comp E = x' := hEx _ hy0'
  obtain ⟨a0, ha0⟩ := hf1A h0
  have hxa0 : 𝓕.x0 a0 = 𝓕''.x0 h0 := by
    rw [← hy0, ← hy0', RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ha0]
  refine ⟨f1.comp E, ⟨fun s => ?_, fun w' w e hw' hw he => ?_⟩, ⟨hb * a0, ?_, fun χ x Fs hA hx => ?_⟩, fun u hu => ?_⟩
  · rw [RingHom.comp_apply, hEs]
    exact hf1s s
  · have hout : ∀ᶠ n in NatHyperfilter₂, ¬ D'.LiesAbovePlaceSet₂ ↑S'' (w' n) := by
      filter_upwards [hw', hw, he] with n hn' hn hov
      exact not_in_S'' Y.L.hF S S'' hin hov.1 (fun ⟨v, hv, ho⟩ => hn' ⟨v, Or.inl hv, ho⟩)
        (fun ⟨v, hv, ho⟩ => hn ⟨v, Or.inl hv, ho⟩)
    have hoff : Off (sq D' S'' h'' σ hσ hle hq'') w' := by
      filter_upwards [hout, hw', hσe] with n hn hn' he'
      rintro ⟨v, hv, ho⟩
      rcases hv with hv | hv
      · exact hn ⟨v, hv, ho⟩
      · refine hn' ⟨v, Or.inr ?_, ho⟩
        have e1 : (sq D' S'' h'' σ hσ hle hq'').AuxiliaryPlaceSet₂ n = D'.AuxiliaryPlaceSet₂ n := by
          unfold Datum.AuxiliaryPlaceSet₂
          simp only [he']
        rw [e1] at hv
        exact hv
    rw [← Polynomial.map_map, hEH w' hout]
    exact hf1H w' w e hoff hw he
  · rw [map_mul, hxa0]
    exact mul_ne_zero hbx hh0
  · rw [map_mul, map_mul] at hx
    obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨χ'', Fs'', hA'', hBC⟩ := hbA χ x Fs hA hx1
    have hne : (x.comp f1) (algebraMap _ _ h0) ≠ 0 := by
      rw [RingHom.comp_apply, ha0]
      exact hx2
    obtain ⟨χ1, Fs1, hA1, hT⟩ := hEA χ'' (x.comp f1) Fs'' hA'' hne
    refine ⟨χ1, Fs1, hA1, ?_⟩
    filter_upwards [hBC, hT] with n h1 h2
    exact h2 D.K (Fs n) h1
  · rw [RingHom.mem_ker] at hu ⊢
    rw [← hx', RingHom.comp_apply, RingHom.comp_apply]
    show y0 ((f1.comp E) u) = 0
    rw [hu, map_zero]

end ArtinGaloisProofs.ShiftedDatumTransfer
