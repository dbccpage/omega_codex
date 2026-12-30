import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.IsobaricHigherLevel
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.EquivariantPushforward
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.LocalTranslations
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearTransport
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalSystemForm
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem card_satake_parameter_eq_rank (Sb : RamanujanSelberg.RealIsobaricSum D.K) (hrk : Sb.rank = D.N) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (h : Sb.HasIsobaricSatakeParameters w a) :
    a.card = D.N := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [← hrk, show Multiset.card (∑ i, (b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-Sb.x i) : ℝ) : ℂ)) = ∑ i, Multiset.card ((b i).map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-Sb.x i) : ℝ) : ℂ)) from Multiset.card_sum _ _]
  simp only [Multiset.card_map]
  exact Finset.sum_congr rfl fun i _ => (hb i).1

theorem diag_det_ne {w : RamanujanSelberg.Pl D.K} {d : Fin D.N → w.adicCompletion D.K} (h : ∀ a, d a ≠ 0) :
    (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun a _ => h a

end ArtinGaloisProofs.CuspidalSystemForm

namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
open ArtinGaloisProofs.CuspidalSystemForm

theorem ptCuspN4_holds : PtCuspN4 := by
  unfold PtCuspN4 PtCuspN3 PtCuspN2
  intro hDT hCN hPM _ hMu hQA hQC _ _ _ _ _ _ _ _ _
  intro B D c W0 C hOK hSp n χ f hfin hLev hE i hOcc Sb hr hrk hs hSat
  obtain ⟨hNS, hyp226⟩ := hOK
  have hm := hMu B D χ hfin
  obtain ⟨πU, hπ, c0, hc0⟩ := hQA B D c W0 C hyp226 hNS hSp n χ f hfin hm hLev hE
  obtain ⟨c1, hc1⟩ := hQC B D c W0 hyp226 hNS n χ f hfin hm hLev hE πU hπ
  obtain ⟨c2, hc2⟩ := hPM B D c W0 n f
  obtain ⟨c3, hc3⟩ := ArtinGalois.Fam.productLevelAtPoint_holds B D c W0 n χ f ⟨hyp226, hNS, hfin, hm, hLev, hE⟩
  let cc := max (max c0 c1) (max (max c2 c3) 1)
  have hcc : 1 ≤ cc := by omega
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (hc2 cc (by omega))
  obtain ⟨m, σ, hσ⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_sig W0
  obtain ⟨U', Uw, hP, hUw, hcoh⟩ := hc1 cc (by omega) o (Fin m → ℂ) σ hσ
  obtain ⟨U'', Uw'', hP'', hUw'', -, hnorm, -⟩ := hc3 cc (by omega)
  have hUU : Uw'' = Uw := funext fun w => SetLike.coe_injective ((hUw'' w).trans (hUw w).symm)
  subst hUU
  have hU'' : U'' = U' := SetLike.ext fun x => (hP''.1 x).trans (hP.1 x).symm
  subst hU''
  let S : Set (RamanujanSelberg.Pl D.K) := {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}
  have hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U'' Uw'' S := ArtinGaloisProofs.ProductLevelGenEigenspace.lev_of hyp226 hfin hE hcc hP hUw
  have key : ∀ w : RamanujanSelberg.Pl D.K, ∃ A : Multiset ℂ, ∀ h : w ∉ S, Sb.HasIsobaricSatakeParameters w A ∧
      ∀ k, 0 < k → k ≤ D.N → f (T D c n ⟨w, h⟩ k) = B.iC.symm (ev D w k A) := by
    intro w
    by_cases h : w ∈ S
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨a, ha, ha'⟩ := hSat ⟨w, h⟩
      exact ⟨a, fun _ => ⟨ha, ha'⟩⟩
  choose A hA using key
  have hAev : ∀ (w : RamanujanSelberg.Pl D.K) (h : w ∉ S) (k : ℕ), 0 < k → k ≤ D.N →
      ev D w k (A w) = B.iC (f (T D c n ⟨w, h⟩ k)) := fun w h k hk hkN => by
    rw [(hA w h).2 k hk hkN, RingEquiv.apply_symm_apply]
  obtain ⟨e, einj, esemi, erng, eT, eU, eR, -⟩ := hcoh i
  obtain ⟨e', einj', esemi', erng', eT', eU', eR', -⟩ := hcoh D.β
  obtain ⟨g, hg0, hgR, hgT, -⟩ := hc0 cc (by omega) o i
  obtain ⟨g', hg0', hgR', hgT', -⟩ := hc0 cc (by omega) o D.β
  obtain ⟨x, hxZ, hxB, hxk⟩ := ArtinGaloisProofs.ProductLevelGenEigenspace.exists_generalised_eigenclass_of_occurs hOcc
  have hxF : g x ∈ UnitPartEigenspace o i := by
    rw [← ArtinGaloisProofs.cmpin.map_g_eq C o i g hg0 hgR hgT]
    refine Submodule.mem_map_of_mem ((ArtinGaloisProofs.cmpin.mem_generalisedCycles_iff_generators C f i).2 ⟨hxZ, fun w j => ?_⟩)
    obtain ⟨k, hk⟩ := hxk w j
    exact ⟨k, hk⟩
  have hxT := (Submodule.mem_inf.1 hxF).2
  have hzGE : e (g x) ∈ GeneralisedHeckeEigenspace₂ D U'' σ S A i := by
    refine ArtinGaloisProofs.ProductLevelGenEigenspace.mem_GE fun w hw j ϖ hϖ t ht φ hφ => ?_
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hxT ⟨w, hw⟩) j)
    refine ⟨k, ?_⟩
    rw [ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom e esemi (cohomologyEndomorphism i (cochainMapOfHom D (o.T ⟨w, hw⟩ j))) _
      (fun y => eT ⟨w, hw⟩ j ϖ t φ hϖ ht hφ y) (f (T D c n ⟨w, hw⟩ (j.val + 1))) _
      (hAev w hw (j.val + 1) (Nat.succ_pos _) j.isLt) k (g x), hk, map_zero]
  have hz0 : e (g x) ≠ 0 := fun h => hxB ((hg0 x hxZ).1 (einj (h.trans (map_zero e).symm)))
  have hcard : ∀ w ∉ S, (A w).card = D.N := fun w hw => card_satake_parameter_eq_rank Sb hrk (hA w hw).1
  have hnz : GeneralisedHeckeEigenspace₂ D U'' σ S A i ≠ ⊥ := fun h => hz0 (by simpa [h] using hzGE)
  have hnorm1 := hCN D σ hσ U'' Uw'' S A i hL hcard hnz
  have hinf : Infinite (RamanujanSelberg.Pl D.K) := ArtinGaloisProofs.e_e51.infinite_places₄ D.K
  obtain ⟨w1, hw1⟩ := hL.2.1.exists_notMem
  have hx0 : ∀ j, Sb.x j = 0 := fun j => ArtinGaloisProofs.IsobaricFromComparison.exp_eq_zero Sb hr (hA w1 hw1).1 (hnorm1 w1 hw1) j
  obtain ⟨φ, hN, hcusp, hsph, hφsat⟩ := ArtinGaloisProofs.IsobaricFromComparison.exists_form Sb hr hrk hs hx0
  refine ⟨φ, hcusp, hsph, ArtinGaloisProofs.IsobaricFromComparison.evF_of_hecke_eigenvalues f A hE hcusp hsph hN (fun w => hφsat _ _ (hA w.1 w.2).1)
    (fun w j hj hjN => (hA w.1 w.2).2 j hj hjN), ?_⟩
  obtain ⟨L, hL0, hLGE, hLcom⟩ := hDT D (basic D) σ hσ U'' Uw'' S ⟨D.N, hN, φ, hcusp⟩ A rfl hL hsph
    (fun w hw => hφsat _ _ (hA w hw).1) i (e (g x)) hzGE hz0
  have hr' : ∀ y, e y ∈ GeneralisedHeckeEigenspace₂ D U'' σ S A i → L (e y) ∈ Set.range e' := by
    intro y hy
    rw [erng']
    simp only [SetLike.mem_coe, RightTranslationEigenspace, Submodule.mem_iInf]
    intro u hu ψ hψ
    rw [LinearMap.mem_ker]
    have h1 := hLcom u ψ (levelSubgroup_supp hcc hL.2.2.1 rfl hu) (isHk_of_isRt_of_normalizes (fun z hz => by
      have := hnorm u⁻¹ (inv_mem hu) z hz
      rwa [inv_inv] at this) hψ) (e y) hy
    have hr : e y ∈ RightTranslationEigenspace D U'' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) i := by
      rw [← SetLike.mem_coe, ← erng]; exact ⟨y, rfl⟩
    simp only [RightTranslationEigenspace, Submodule.mem_iInf] at hr
    have h2 : CohomologyEndomorphism₂ D U'' σ ψ i (e y) = inverseNebentypusValue f u • e y := by
      have := hr u hu ψ hψ
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
      exact this
    rw [LinearMap.sub_apply, sub_eq_zero, ← h1.2, h2, map_smul]
    rfl
  let F := tr B.iC e esemi e' esemi' (GeneralisedHeckeEigenspace₂ D U'' σ S A i) einj' L hr'
  have hcom : ∀ (t : FiniteAdelicGL₁₁ D), Supp Uw'' S t → ∀ (Ai : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc i))
      (Ab : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) (l : Ql B.p), l ≠ 0 →
      (∀ ψ, IsDoubleCosetHeckeOperator₃ D U'' σ t ψ → ∀ y, CohomologyEndomorphism₂ D U'' σ ψ i (e y) = B.iC l • e (Ai y)) →
      (∀ ψ, IsDoubleCosetHeckeOperator₃ D U'' σ t ψ → ∀ y, CohomologyEndomorphism₂ D U'' σ ψ D.β (e' y) = B.iC l • e' (Ab y)) →
      IntertwinesOnSubmodule (pre B.iC e esemi (GeneralisedHeckeEigenspace₂ D U'' σ S A i)) F Ai Ab := by
    intro t ht Ai Ab l hl h h'
    obtain ⟨ψ, hψ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U'' Uw'' S hL t
    exact intertwinesOnSubmodule_transport B.iC e esemi e' esemi' _ einj' L hr' _ _ Ai Ab l hl (h ψ hψ) (h' ψ hψ) (hLcom t ψ ht hψ)
  have hU : ∀ w, IntertwinesOnSubmodule (pre B.iC e esemi (GeneralisedHeckeEigenspace₂ D U'' σ S A i)) F (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)))
      (cohomologyEndomorphism D.β (cochainMapOfHom D (o.U w))) := by
    intro w
    have hne : πU w ≠ 0 := fun h => by
      have h' := hπ w
      unfold IsUnif at h'
      rw [h, map_zero] at h'
      exact WithZero.exp_ne_zero h'.symm
    obtain ⟨G, hG, -⟩ := loc_gl w.1 _ (diag_det_ne
      (d := fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹)
      fun a => by split_ifs <;> simp [hne])
    have hS : w.1 ∈ S := by
      obtain ⟨v, hv, hov⟩ := w.2
      exact ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), hov⟩
    have hs' : ∀ w', w' ≠ w.1 → comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N G) w' = 1 := fun w' h' => by
      rw [comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h' G, Units.val_one]
    have hw' : comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N G) w.1 =
        Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) := by
      rw [comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, hG]
    exact hcom _ (supp_loc hS G) _ _ _ (ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne (basic D) ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ hne)
      (fun ψ hψ => eU w _ _ ψ hs' hw' hψ) (fun ψ hψ => eU' w _ _ ψ hs' hw' hψ)
  have hR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) (plus : Bool),
      (if plus then k ≤ B.b + 1 else k ≤ B.b) → IntertwinesOnSubmodule (pre B.iC e esemi (GeneralisedHeckeEigenspace₂ D U'' σ S A i)) F
        (cohomologyEndomorphism i (cochainMapOfHom D (if plus then o.P w k else o.M w k)))
        (cohomologyEndomorphism D.β (cochainMapOfHom D (if plus then o.P w k else o.M w k))) := by
    intro w k plus hk
    obtain ⟨j, em, hov, hem, hne⟩ := emb_ex n w.2
    obtain ⟨G, hG, -⟩ := loc_gl w.1 _ (diag_det_ne
      (d := fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
        (if Str D w.1 then em (D.unif j n) else (em (D.unif j n))⁻¹) else 1)
      fun a => by split_ifs <;> simp [hne])
    have hS : w.1 ∈ S := by
      obtain ⟨v, hv, hov'⟩ := w.2
      exact ⟨v, Or.inr hv, hov'⟩
    have hs' : ∀ w', w' ≠ w.1 → comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N G) w' = 1 := fun w' h' => by
      rw [comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h' G, Units.val_one]
    have hw' : comp D (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N G) w.1 =
        Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
          (if Str D w.1 then em (D.unif j n) else (em (D.unif j n))⁻¹) else 1) := by
      rw [comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, hG]
    refine hcom _ (supp_loc hS G) _ _ 1 one_ne_zero (fun ψ hψ y => ?_) (fun ψ hψ y => ?_)
    · rw [map_one, one_smul]
      exact eR w k plus hk j n hov em hem _ ψ hs' hw' hψ y
    · rw [map_one, one_smul]
      exact eR' w k plus hk j n hov em hem _ ψ hs' hw' hψ y
  let y0 : pre B.iC e esemi (GeneralisedHeckeEigenspace₂ D U'' σ S A i) := ⟨g x, hzGE⟩
  have hspec : e' (F y0) = L (e (g x)) := tr_spec B.iC e esemi e' esemi' _ einj' L hr' y0
  have hyF : F y0 ∈ UnitPartEigenspace o D.β := by
    unfold UnitPartEigenspace at hxF ⊢
    simp only [Submodule.mem_inf, Submodule.mem_iInf] at hxF ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hxF
    refine ⟨⟨⟨fun w => push (hU w) (fun a => ‖a‖ = 1) (x := y0) (h1 w),
      fun w => push (hR w (B.b + 1) true le_rfl) (fun a => ‖a‖ = 1) (x := y0) (h2 w)⟩,
      fun w j => push (((hR w j.val true (by simp; omega)).smul _).sub (IntertwinesOnSubmodule.one.smul _)) (fun a => ‖a‖ < 1)
        (x := y0) (h3 w j),
      fun w j => push (((hR w j.val false (by simp; omega)).smul _).sub ((hR w (B.b + 1) true le_rfl).smul _))
        (fun a => ‖a‖ < 1) (x := y0) (h4 w j)⟩, fun w j => ?_⟩
    have hmem := hLGE _ hzGE
    rw [← hspec] at hmem
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif w.1
    obtain ⟨ψ, hψ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U'' Uw'' S hL (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N (dg w.1 (j.val + 1) ϖ))
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hmem
    have h5 := hmem w.1 w.2 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ϖ hϖ _ (isLoc_blockScalarDiagonal w.1 (j.val + 1) ϖ) ψ hψ
    rw [Submodule.mem_iSup_of_directed] at h5
    · obtain ⟨k, hk⟩ := h5
      simp only [LinearMap.mem_ker] at hk
      have hsp := ArtinGaloisProofs.ProductLevelGenEigenspace.semi_pow B.iC.toRingHom e' esemi' (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w j)))
        (CohomologyEndomorphism₂ D U'' σ ψ D.β)
        (fun y => eT' w j ϖ _ ψ hϖ (isLoc_blockScalarDiagonal w.1 (j.val + 1) ϖ) hψ y) (f (T D c n w (j.val + 1))) _
        (hAev w.1 w.2 (j.val + 1) (Nat.succ_pos _) j.isLt) k (F y0)
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, einj' ((hsp.symm.trans hk).trans (map_zero e').symm)⟩
    · refine Monotone.directed_le fun a b hab z hz => ?_
      rw [LinearMap.mem_ker] at hz ⊢
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_comm a d, pow_add, Module.End.mul_apply, hz, map_zero]
  have hy0 : F y0 ≠ 0 := fun h => hL0 (by rw [← hspec, h, map_zero])
  rw [ArtinGaloisProofs.cmpin.dimH2_eq_finrank_sub_finrank_boundaries, ArtinGaloisProofs.cmpin.finrank_eq C D.β g' hg0']
  intro h
  have : F y0 ∈ (ArtinGaloisProofs.cmpin.GeneralisedEigenCycles C f D.β).map g' := by
    rw [ArtinGaloisProofs.cmpin.map_g_eq C o D.β g' hg0' hgR' hgT']; exact hyF
  rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at this
  exact hy0 this

end ArtinGalois.Fam
