import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AuxiliaryStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPoles.BoundNearShift
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPoles.Factorization
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section

open ArtinGaloisProofs.e_claim ArtinGaloisProofs.AutomorphicInductionCharacters ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.BaseChangeIntermediate in
theorem ArtinGalois.TemperedRankinSelbergFiniteness.nClaim_holds : ArtinGalois.TemperedRankinSelbergFiniteness.NClaim := by
  intro hM hB k _ _ hTP π π' hπ hπ'
  have hI := hB.ip
  have hO := hM.orth
  have hL := hM.lrs
  have hOE := hM.orthE
  obtain ⟨δ, hδ, -, hδe⟩ := (hB.tw k).2.1 π hπ
  obtain ⟨S1, hS1, hS1e, -⟩ := hTP δ π' hδ hπ'
  refine ⟨S1.r, S1.f, fun π'' hπ'' hT => ?_⟩
  obtain ⟨U, hUs, hUe, hUu⟩ := hTP π π'' hπ hπ''
  have hU : IsSum U := ⟨hUu (Or.inr hT), hUs⟩
  refine ⟨U, hU, hUe, fun hn => ?_⟩
  have hgπ' := form_g hI hO hL π' hπ'
  obtain ⟨x0, hx0⟩ : ∃ x0, Pair (isobaricSumDatum U) (cuspFormDatum π') x0 := by
    rw [datS_eq_sum_datF hU.1]
    exact pair_sum hI Finset.univ (fun i => cuspFormDatum (U.f i)) hgπ' (fun i _ => form_g hI hO hL _ (hU.2 i))
      fun i _ => ⟨_, (hO k _ _ (hU.2 i) hπ').2⟩
  have hx0c : x0 = (cnt U.f π' : ℂ) := by
    rw [← ip_eq_of_pair hI hx0, ip_datS_datF_eq_cnt hI hO hL hU π' hπ']
  have hAE2 : EqAtAlmostAllPlaces (isobaricSumDatum S1) (star (cuspFormDatum π) * cuspFormDatum π') := ae_trans hS1e (ae_mul hδe (ae_refl _))
  have hev := hUe.and hAE2
  set B : Finset (RamanujanSelberg.Pl k) := (Filter.eventually_cofinite.1 hev).toFinset
  have hgood : ∀ v ∉ B, (∀ m, 0 < m → isobaricSumDatum U v m = (cuspFormDatum π * cuspFormDatum π'') v m) ∧
      (∀ m, 0 < m → isobaricSumDatum S1 v m = (star (cuspFormDatum π) * cuspFormDatum π') v m) := by
    intro v hv
    by_contra h
    exact hv ((Filter.eventually_cofinite.1 hev).mem_toFinset.2 h)
  obtain ⟨ϑ, hϑ, hbU, hbπ'⟩ := exists_common_bound_of_HB (sum_g hI hO hL hgπ' hU).2 (hL k π' hπ')
  have hcut : Pair (cut B (isobaricSumDatum U)) (cuspFormDatum π') x0 :=
    (hB.adj k k).2.2.2.2 _ _ _ _ ϑ hϑ hbU (bd_cut B hbU) hbπ' (ae_cut B _) hx0
  choose H hHm hHe hHa using fun i => hOE k π'' (S1.f i) hπ'' (hS1 i)
  have hd : Conv (cuspFormDatum π'') := (hO k π'' π'' hπ'' hπ'').2.1
  have hg : ∀ i, Conv (cuspFormDatum (S1.f i)) := fun i => (hO k _ _ (hS1 i) (hS1 i)).2.1
  obtain ⟨P, R, hP, hR⟩ := factor B (a := isobaricSumDatum U) (b := cuspFormDatum π') (c0 := cuspFormDatum π) π'' S1
    (fun v hv m hm => (hgood v hv).1 m hm) (fun v hv m hm => (hgood v hv).2 m hm) hd hg H
    (fun i z hz => hHe i z hz)
  have hre := core (Z (cut B (isobaricSumDatum U)) (cuspFormDatum π')) P S1.x H (fun i => Z (cuspFormDatum π'') (cuspFormDatum (S1.f i))) R x0
    (differentiableOn_Z_re_pos hcut.1 hcut.2.1) hP hHm hHa hR
    (fun i _ => ⟨fun x hx => (hHe i x (by simpa using hx)).symm, by
      have := (hO k π'' (S1.f i) hπ'' (hS1 i)).2.2.2
      rwa [if_neg (hn i)] at this⟩) hcut.2.2
  rw [hx0c, Complex.natCast_re] at hre
  have h0 : cnt U.f π' = 0 := by
    have : (cnt U.f π' : ℝ) ≤ 0 := hre
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  rw [hx0c, h0, Nat.cast_zero] at hx0
  exact hx0
