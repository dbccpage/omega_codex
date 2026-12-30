import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.GaloisOperators
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.OperatorsAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.InvariantEigenspace
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.PointToCohomology
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.StandardCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.SignGaloisHecke
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceFiniteOrderPoints
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open ArtinGaloisProofs.GenEigenspaceTensorSums ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql AbsGaloisRat)

theorem sgnCmpN7_holds : ArtinGalois.Fam.SgnCmpN7 := by
  unfold ArtinGalois.Fam.SgnCmpN7 ArtinGalois.Fam.SignComparisonOfFinOrderPointOperators
  intro hgT hgK hgmul hform hisoN hFD hBr hWt hDeg hCnt hAd hPerm hBaseGaloisPointRelation
  intro hOps _ hMu hQ hQC hInt hGK hP h42 h43 hGI hFl hI hLLC hRestrictionMapsStabilizers
  intro B D c W0 C hOK hSpec hGal n χ φ f y hfin hF hSph hInv hEv hy
  subst hy
  have hyp226 : D.Neat := hOK.2
  have hNS : D.LevelSupportedAwayFromP := hOK.1
  have hm : ∀ τ, χ.m τ = 0 := hMu B D χ hfin
  have hφ : IsAlmostSphericalCuspForm φ := ⟨hF.1, hSph⟩
  have hlam : lamOf χ = basic D := lamOf_basic hm
  have hw : HasWt (basic D) φ := hlam ▸ hF.2.2.1
  have hN : 0 < D.N := ArtinGaloisProofs.f2_21pt.N_pos D
  obtain ⟨F, hn, hFs, hsp, hwt, hh, -, σ1, -, hl1⟩ := exists_form (D := D) hI hN hφ
  obtain ⟨N', hN', ψF, hcF⟩ := F
  dsimp only at hn
  subst hn
  obtain ⟨fm, hnm, hmem, hms, hmsat, hreg⟩ := hWt D (basic D) ⟨_, hN', ψF, hcF⟩ rfl hFs ((hwt _).2 hw)
  obtain ⟨N'', hN'', ψm, hcm⟩ := fm
  dsimp only at hnm
  subst hnm
  have hhm : ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψm a := fun w a h => hmsat w a (hh w a h)
  have hspm : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψm := space_eq_of_satake_eq hφ ⟨hcm, hms⟩ hhm
  have hwm : HasWt (basic D) ψm := hasWt_of_space_eq hspm hw
  have hinvm : IsInv (D := D) ψm := by
    intro g hg
    have h := hInv g hg
    simp only [HasSatakeParameters₂, hspm] at h ⊢
    exact h
  obtain ⟨m, σ, hσ⟩ := exists_sig W0
  obtain ⟨wt, hiswt⟩ := hBr D (basic D) σ hσ
  obtain ⟨πU, hπ, a1, hA1⟩ := hQ B D c W0 C hyp226 hNS hSpec n χ f hfin hm hF.2.1 hEv.1
  obtain ⟨a0, hA0⟩ := ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_hom hfin hEv
  obtain ⟨a2, hA2⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hF.2.1 hEv.1 πU hπ
  obtain ⟨a3, hA3⟩ := hCnt B D c W0 hyp226 hNS n χ f φ hfin hm hF.2.1 hF.1 hSph hEv πU hπ
  obtain ⟨a4, hA4⟩ := invNebentypusAtPoint_gal hfin hEv
  obtain ⟨a5, hA5⟩ := ArtinGalois.Fam.productLevelAtPoint_holds B D c W0 n χ f ⟨hyp226, hNS, hfin, hm, hF.2.1, hEv.1⟩
  obtain ⟨cc, hb⟩ : ∃ cc, max (max a0 a1) (max (max a2 a3) (max a4 a5)) ≤ cc := ⟨_, le_rfl⟩
  obtain ⟨hcc, hmul⟩ := hA0 cc (by omega)
  obtain ⟨U₁, Uw₁, -, -, -, -, H⟩ := hA5 cc (by omega)
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (fun w hw => ArtinGaloisProofs.PadicCoefficientOperators.exists_bracketOperator_atPoint H hcc w hw)
  obtain ⟨g1, hk1, hr1, ht1, hh1, hg1⟩ := hA1 cc (by omega) o (D.β + 1)
  obtain ⟨g0, hk0, hr0, ht0, hh0, hg0⟩ := hA1 cc (by omega) o D.β
  obtain ⟨U', Uw, hPartsDef24, hUw, E, hE', hGam⟩ := hA2 cc (by omega) o (Fin m → ℂ) σ hσ
  have hE : ∀ i, DegreeComparisonClauses o (U' := U') (σ := σ) i (E i) := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hE' i
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw (badPlacesAtLevel D n) := lev_of hyp226 hfin hEv.1 hcc hPartsDef24 hUw
  have hsatF : ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∃ a, SatAt w φ a := fun w hw => by
    obtain ⟨-, ψ, hψ, h0, a, ha⟩ := hF.2.2.2.1 w hw
    exact ⟨a, ψ, hψ, h0, ha⟩
  have hsat : ∀ w ∉ badPlacesAtLevel D n, RamanujanSelberg.Sat w ψm (chosenSatakeParameter₂ φ w) := fun w h => hhm w _ (chosenSatakeParameter_spec (hsatF w h))
  have hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ badPlacesAtLevel D n → ∀ k, 0 < k → k ≤ D.N →
      ev D w.1 k (chosenSatakeParameter₂ φ w.1) = B.iC (f (T D c n w k)) := fun w h k h0 hk => ev_chosenSatakeParameter hEv w (hsatF w.1 h) k h0 hk
  have hl : ∀ w, ArtinGalois.Aut.Loc w ψm (σ1 w) := fun w => loc_back hφ ⟨hcm, hms⟩ hhm (hl1 w)
  obtain ⟨G0, hG0i, hG0r, hG0a⟩ := ex_G0 (F := ⟨_, hN'', ψm, hcm⟩) (A := chosenSatakeParameter₂ φ) (σw := σ1) (hP D).2 hσ rfl hL.2.1 hL
    hms hsat hl hwm
  obtain ⟨Y1, _, _, G1, ρ1, hG1i, hG1r, hG1a⟩ := exists_module_map_onto_generalised_eigenspace (F := ⟨_, hN'', ψm, hcm⟩) (A := chosenSatakeParameter₂ φ) (σw := σ1) hDeg hσ rfl
    hL.2.1 hL hms hsat hl (D.β + 1)
  have hfd : ∀ w, FiniteDimensional ℂ (Fix (σ1 w) (Uw w)) :=
    (hFl _ _ φ Uw σ1 hF.1 hSph hl1 (fun w => (hL.2.2.2.1 w).1) hPartsDef24.2).2
  obtain ⟨P, hPm, hP1, hP0⟩ := proj_exists (A := chosenSatakeParameter₂ φ) o hcc hL hL.2.1 hUw hmul hA E hE G1 G0 ρ1 (tensorFactorAction σ1 Uw) hG1r
    hG1a hG0a hfd hπ hG0r hG1i hG0i (fun _ _ h => tensorFactorAction_commute h)
  have hne : ∃ i, GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) (chosenSatakeParameter₂ φ) i ≠ ⊥ := by
    refine ⟨D.β, fun hbot => ?_⟩
    obtain ⟨d, hd, hdim⟩ := hFD B D hyp226 hNS n χ φ hF hSph
    have hfr := ((hA3 cc (by omega) o).1 hF).2 d hdim
    have hnb : UnitPartEigenspace o D.β ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hfr
      omega
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    have := map_GE o (E D.β) (hE _).smul (hE _).eT (fun _ h => h) hA hx
    exact hx0 ((hE _).inj (((Submodule.mem_bot ℂ).1 (hbot.le this)).trans (map_zero _).symm))
  have hGF : GaloisOccurrenceProperties C := galoisOccurrenceProperties_of_spec hgT hgK hgmul hform hisoN hOK hSpec
  refine ⟨wt, Fin m → ℂ, inferInstance, inferInstance, σ, U', Uw, badPlacesAtLevel D n, ⟨_, hN'', ψm, hcm⟩, chosenSatakeParameter₂ φ, rfl, hiswt, hL,
    hms, hreg, hinvm, hsat, hne, semilinearMapAtPoint C f o _ g1 (hE (D.β + 1)), semilinearMapAtPoint C f o _ g0 (hE D.β),
    fun x hx => semilinearMapAtPoint_GE C f o _ g1 _ hk1 hr1 ht1 hA hx, fun x hx h => semilinearMapAtPoint_ker C f o _ g1 _ hk1 hx h,
    fun x hx => semilinearMapAtPoint_bd C f o _ g1 _ hk1 hx, fun x hx h => semilinearMapAtPoint_ker C f o _ g0 _ hk0 hx h,
    fun x hx => semilinearMapAtPoint_bd C f o _ g0 _ hk0 hx, ⟨P, hPm, fun x hx => ?_, fun z hz => ?_⟩, fun h => ?_, fun g hg => ?_⟩
  · exact hP1 _ (ge_fix C f o _ g1 hk1 hr1 ht1 hx)
  · obtain ⟨v, hv, e⟩ := hP0 z hz
    obtain ⟨x, hx, e'⟩ := semilinearMapAtPoint_onto C f o _ g0 (hE D.β) hk0 hr0 ht0 hv
    exact ⟨x, hx, e'.trans e⟩
  · obtain ⟨ψ0, hψ0⟩ := ArtinGaloisProofs.PadicCoefficientOperators.exists_isTwistedHeckeOperator H h
    obtain ⟨Q, hQm, hQ1, hQ0⟩ := exists_intertwining_hecke_pair (A := chosenSatakeParameter₂ φ) o hcc hL hL.2.1 hUw hmul E hE G1 ρ1 hG1r hG1a h ψ0 hψ0
    refine ⟨Q, hQm, fun x hx => ?_, fun x hx => ?_⟩
    · exact ⟨(semilinearMapAtPoint_hY_mulVec C f o _ g1 (hE (D.β + 1)) hψ0 hh1 hx).1, (semilinearMapAtPoint_hY_mulVec C f o _ g1 (hE (D.β + 1)) hψ0 hh1 hx).2.trans (hQ1 _).symm⟩
    · exact ⟨(semilinearMapAtPoint_hY_mulVec C f o _ g0 (hE _) hψ0 hh0 hx).1, (semilinearMapAtPoint_hY_mulVec C f o _ g0 (hE _) hψ0 hh0 hx).2.trans (hQ0 _).symm⟩
  · have hg' : GalK D g⁻¹ := hBaseGaloisPointRelation B D g hg
    obtain ⟨φp, hφp⟩ := exGal hAd hPerm hRestrictionMapsStabilizers hcc H (hA4 cc (by omega)) g hg hg'
    obtain ⟨α, Ah, J, ψ, hdat, hcomm⟩ := hGam g hg hg' φp hφp
    have hfix := act_fix C hGF ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum hfin hF hSph hEv hInv (ArtinGaloisProofs.f7_71.galK_inv hg)
    refine ⟨α, Ah, J, ψ, hdat, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · exact (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (ArtinGaloisProofs.GaloisOperatorSign.galois_operator_mem_generalised_eigenspace C hGF n f hg hfix ((ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f x).2 hx))
    · exact (semilinearMapAtPoint_gY_mulVec C f o _ g1 _ (hg1 g hg hg' φp hφp) hx).trans (hcomm _ _)
    · exact (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (ArtinGaloisProofs.GaloisOperatorSign.galois_operator_mem_generalised_eigenspace C hGF n f hg hfix ((ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f x).2 hx))
    · exact (semilinearMapAtPoint_gY_mulVec C f o _ g0 (hE _) (hg0 g hg hg' φp hφp) hx).trans (hcomm _ _)

end ArtinGalois.Fam
