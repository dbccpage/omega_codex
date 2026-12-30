import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceFiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CuspidalPoints
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems

theorem pointCohomologyOfFinOrderPointOperators_holds : PointCohomologyOfFinOrderPointOperators := by
  unfold PointCohomologyOfFinOrderPointOperators PointCohomologyOfMuZero
  intro hPM hBr hMu hQA hQC _ _ _
  intro B D c W0 C hOK hSp n χ f hfin hLev hE i hOcc
  obtain ⟨hNS, hyp226⟩ := hOK
  have hm := hMu B D χ hfin
  obtain ⟨πU, hπ, c0, hc0⟩ := hQA B D c W0 C hyp226 hNS hSp n χ f hfin hm hLev hE
  obtain ⟨c1, hc1⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hLev hE πU hπ
  obtain ⟨c2, hc2⟩ := hPM B D c W0 n χ f hfin hE
  let cc := max (max c0 c1) (max c2 1)
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (hc2 cc (by omega))
  obtain ⟨g, hg0, -, hgT, -⟩ := hc0 cc (by omega) o i
  obtain ⟨m, σ, hσ⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  obtain ⟨wt, hwt⟩ := hBr D (basic D) σ hσ
  obtain ⟨U', Uw, hP, hUw, hcoh⟩ := hc1 cc (by omega) o (Fin m → ℂ) σ hσ
  obtain ⟨e, einj, esemi, -, eT, -⟩ := hcoh i
  obtain ⟨x, hxZ, hxB, hxk⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_generalised_eigenclass_of_occurs hOcc
  have key : ∀ (w : RamanujanSelberg.Pl D.K), ∃ A : Multiset ℂ, A.card = D.N ∧ ∀ (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (k : ℕ),
      0 < k → k ≤ D.N → ev D w k A = B.iC (f (T D c n ⟨w, h⟩ k)) := by
    intro w
    by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
    · obtain ⟨A, hA, -⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.multiset_esymm D.N fun _ => 0
      exact ⟨A, hA, fun h' => absurd h h'⟩
    · obtain ⟨A, hA, hA'⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.multiset_esymm D.N
        fun k => B.iC (f (T D c n ⟨w, h⟩ k)) / (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (k * (D.N - k))
      refine ⟨A, hA, fun _ k hk hkN => ?_⟩
      unfold ev
      rw [hA' k hk hkN]
      refine mul_div_cancel₀ _ (pow_ne_zero _ ?_)
      exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => w.ne_bot
        (Ideal.absNorm_eq_zero_iff.1 h0)))).ne'
  choose A hA hAev using key
  refine ⟨wt, m, σ, U', Uw, A, i, hwt, ArtinGaloisProofs.ProductLevelGenEigenspace.lev_of hyp226 hfin hE (by omega) hP hUw, fun w _ => hA w,
    fun hbot => ?_, fun w k hk hkN => ?_⟩
  · have hmem : e (g x) ∈ GeneralisedHeckeEigenspace₂ D U' σ {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w} A i := by
      refine ArtinGaloisProofs.ProductLevelGenEigenspace.mem_GE fun w hw j ϖ hϖ t ht φ hφ => ?_
      obtain ⟨k, hk⟩ := hxk ⟨w, hw⟩ j
      refine ⟨k, ?_⟩
      rw [ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom e esemi (cohomologyEndomorphism i (cochainMapOfHom D (o.T ⟨w, hw⟩ j))) _
        (fun y => eT ⟨w, hw⟩ j ϖ t φ hϖ ht hφ y) (f (T D c n ⟨w, hw⟩ (j.val + 1))) _
        (hAev w hw (j.val + 1) (Nat.succ_pos _) j.isLt) k (g x)]
      obtain ⟨h1, h2⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.pow_intertwine g (baseChangeCycles C n (chS f) i)
        (Matrix.toLinAlgEquiv' ((C.opT n (T D c n ⟨w, hw⟩ (j.val + 1)) i).map (chS f)))
        (cohomologyEndomorphism i (cochainMapOfHom D (o.T ⟨w, hw⟩ j))) (f (T D c n ⟨w, hw⟩ (j.val + 1)))
        (fun y hy => by
          rw [Matrix.toLinAlgEquiv'_apply]
          exact ArtinGaloisProofs.cmpin.cyc_inv C f _ hy)
        (fun y hy => by
          rw [Matrix.toLinAlgEquiv'_apply]
          exact hgT ⟨w, hw⟩ j y hy) k hxZ
      rw [← h2, (hg0 _ h1).2 ?_, map_zero]
      rw [show f (T D c n ⟨w, hw⟩ (j.val + 1)) • (1 : Module.End (Ql B.p) (Fin (C.rk n i) → Ql B.p)) =
          Matrix.toLinAlgEquiv' (f (T D c n ⟨w, hw⟩ (j.val + 1)) • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (Ql B.p)))
          by rw [map_smul, map_one], ← map_sub, ← map_pow, Matrix.toLinAlgEquiv'_apply]
      exact hk
    rw [hbot, Submodule.mem_bot] at hmem
    exact hxB ((hg0 x hxZ).1 (einj (hmem.trans (map_zero e).symm)))
  · rw [hAev w.1 w.2 k hk hkN, RingEquiv.symm_apply_apply]

end ArtinGalois.Fam
