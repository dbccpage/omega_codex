import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.SlopeShift
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.ElementarySymmetric
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.BreakCriterion.WeilDeligneInvertible
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem breakUnitOfSlopesUnique_holds : BreakUnitOfSlopesUnique := by
  intro hB14 hSU hWi p b κ i f _ H U r γ hκ hcr hHT hWD hγ hf hdeg hi0 hin c
  obtain ⟨hWc, hWHT, hUQ, hWD'⟩ := hWi p b κ i H U hκ hi0 hin hcr hHT
  obtain ⟨r', hr'WD, hr'γ⟩ := hWD' r hWD
  set c0 := κ * i * (2 * b + 1 - i) / 2 with hc0
  have hc0pos : 0 < c0 := by
    have h2 : 2 ≤ i * (2 * b + 1 - i) := by
      rcases (show 2 ≤ i ∨ 2 ≤ 2 * b + 1 - i by omega) with h | h
      · have : 1 ≤ 2 * b + 1 - i := by omega
        nlinarith
      · nlinarith
    have h3 : i * (2 * b + 1 - i) ≤ κ * i * (2 * b + 1 - i) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hκ
    exact Nat.div_pos (by omega) (by norm_num)
  have hHodgeTateWeightsLeOne : ∀ τ M, HasHodgeTateWeightMultiset H (TwistedExteriorPower κ i U) τ M → ∀ m ∈ M, m ≤ 0 := by
    intro τ M hM m hm
    obtain ⟨M0, hM0, hle, -⟩ := hWHT τ
    have e : M = M0 := Multiset.ext.2 fun a => (hM a).trans (hM0 a).symm
    exact hle m (e ▸ hm)
  obtain ⟨s0, hs0⟩ := (hSU p _ H (TwistedExteriorPower κ i U)).2.1 r' 0 hr'WD
  obtain ⟨hyp483, hs0c⟩ := hB14 p _ H (TwistedExteriorPower κ i U) hWc hHodgeTateWeightsLeOne ⟨s0, hs0⟩ s0 hs0
  have hslopesEq : s0 = ((r' γ).charpoly.roots).map fun α => Real.logb p ‖α‖ / f := by
    obtain ⟨r'', N'', hwd'', hs''⟩ := hs0
    rw [hs'' γ hγ f hf hdeg, (hSU p _ H (TwistedExteriorPower κ i U)).1 r'' N'' r' 0 hwd'' hr'WD γ hγ 0 f hdeg]
  obtain ⟨d, hd, hd'⟩ := ArtinGaloisProofs.B3break.roots_cmp (F := PadicAlgClosure p) i ((p : PadicAlgClosure p) ^ (f * c0))⁻¹ (r γ)
  have hr'roots : (r' γ).charpoly.roots = (Finset.univ : Finset (PeriodModule.Sub (2 * b + 1) i)).val.map
      fun s => ((p : PadicAlgClosure p) ^ (f * c0))⁻¹ * ∏ a ∈ s.1, d a := by
    rw [hr'γ γ hγ f hdeg, ← hd']
    unfold ArtinGalois.AutomorphyLiftingGlobalData.lam
    rw [ArtinGaloisProofs.B3break.charpoly_smul_submatrix]
    rfl
  have hdet := ArtinGaloisProofs.B3break.wd_det hWD hγ hdeg
  have hd0 : ∀ a, d a ≠ 0 := by
    intro a ha
    have hmem : (0 : PadicAlgClosure p) ∈ (r γ).charpoly.roots := by
      rw [hd, ← ha]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ a)
    have hroot := Polynomial.isRoot_of_mem_roots hmem
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero, hroot.eq_zero, mul_zero]
  set Ps := (Finset.univ : Finset (PeriodModule.Sub (2 * b + 1) i)).val.map fun s => ∏ a ∈ s.1, d a with hPs
  have hs0' : s0 = Ps.map fun P => Real.logb p ‖P‖ / f + c0 := by
    rw [hslopesEq, hr'roots, hPs, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun s _ => ?_
    exact ArtinGaloisProofs.B3break.slope_shift _ f c0 hf (Finset.prod_ne_zero_iff.2 fun a _ => hd0 a)
  have hc : c = (p : PadicAlgClosure p) ^ (f * c0) * (Ps.map (·⁻¹)).sum := by
    show (p : PadicAlgClosure p) ^ (f * c0) * (((r γ).charpoly.roots).map (·⁻¹)).esymm i = _
    rw [hd, ArtinGaloisProofs.B3break.esymm_sub, hPs, Multiset.map_map]
    rfl
  obtain ⟨k1, k2⟩ := ArtinGaloisProofs.B3break.core' Ps f c0 hf hc0pos s0 hs0' hyp483 (hs0c ▸ hUQ)
  rw [hc]
  refine ⟨k1, k2.trans ⟨fun h0 => ⟨hi0, hin, s0, hs0, h0⟩, fun ⟨_, _, s, hs, h0⟩ => ?_⟩⟩
  rwa [(hSU p _ H (TwistedExteriorPower κ i U)).2.2.1 s0 s hs0 hs]

end ArtinGalois.AutomorphyLiftingGlobalData
