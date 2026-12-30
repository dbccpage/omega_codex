import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.LocalSelections
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.ProductLevel
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

theorem comp_val (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D g w = (atW D w g).val := rfl

theorem comp_one_iff (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D g w = 1 ↔ atW D w g = 1 :=
  ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

theorem eq_loc {u : FiniteAdelicGL₁₁ D} {w : RamanujanSelberg.Pl D.K} {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (h : ∀ w', w' ≠ w → comp D u w' = 1) (hg : comp D u w = g.val) : u = ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g := by
  refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun v => ?_
  by_cases hv : v = w
  · subst hv
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
    exact Units.ext hg
  · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hv]
    exact (comp_one_iff u v).1 (h v hv)

theorem invNebentypusAtPoint_off (u : FiniteAdelicGL₁₁ D) (h : ∀ w, D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → atW D w u = 1) : invNebentypusAtPoint f u = invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) := by
  have h1 : normDetCharacter D u = normDetCharacter D 1 := by
    rw [ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq, ArtinGaloisProofs.NebentypusWeightPart.normDetCharacter_eq]
    exact finprod_congr fun w => finprod_congr fun hw => by rw [h w (Or.inl hw), map_one]
  have h2 : logLowerBlockDet D n u = logLowerBlockDet D n 1 := by
    unfold logLowerBlockDet
    exact finprod_congr fun w => finprod_congr fun hw => by rw [h w (Or.inr hw), map_one]
  simp only [invNebentypusAtPoint, h1, h2]

section lev
variable (hcc : 1 ≤ cc) (hP : IsProd D U' Uw)
  (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
include hcc hUw hm

theorem mem_localLevel₂ {w : RamanujanSelberg.Pl D.K} (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    g ∈ Uw w ↔ ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc ∧ invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) = 1 := by
  rw [← SetLike.mem_coe, hUw, ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc]
  exact ⟨fun h => ⟨h.1, h.2 _ ((ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g _).2 rfl)⟩,
    fun h => ⟨h.1, fun x hx => by rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w g x).1 hx]; exact h.2⟩⟩

theorem loc_component_mem_levelSubgroup {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) (w : RamanujanSelberg.Pl D.K) :
    ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w u) ∈ LevelSubgroup D n cc := by
  rw [ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc]
  have h := hu
  rw [← SetLike.mem_coe, (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc).1] at h
  exact h w

include hP

theorem conj_mem {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) {x : FiniteAdelicGL₁₁ D} (hx : x ∈ U') : u⁻¹ * x * u ∈ U' := by
  rw [ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP] at hx ⊢
  intro w
  obtain ⟨hx1, hx2⟩ := (mem_localLevel₂ hcc hUw hm _).1 (hx w)
  have hw := loc_component_mem_levelSubgroup (Uw := Uw) hcc hUw hm hu w
  rw [mem_localLevel₂ hcc hUw hm, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
  refine ⟨mul_mem (mul_mem (inv_mem hw) hx1) hw, ?_⟩
  rw [hm _ (mul_mem (inv_mem hw) hx1) _ hw, hm _ (inv_mem hw) _ hx1, hx2, mul_one, ← hm _ (inv_mem hw) _ hw,
    inv_mul_cancel, ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm]

end lev

section rt
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}

theorem isRt_of_isHk_of_normalizes {u : FiniteAdelicGL₁₁ D} (hn : ∀ x ∈ U', u⁻¹ * x * u ∈ U') {ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)}
    (h : IsDoubleCosetHeckeOperator₃ D U' σ u ψ) : IsRightTranslation D U' σ u ψ := by
  intro F g
  have ho : MulAction.orbit U' (u : FiniteAdelicGL₁₁ D ⧸ U') = {(u : FiniteAdelicGL₁₁ D ⧸ U')} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨v, rfl⟩
    show ((v.1 * u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = _
    rw [QuotientGroup.eq]
    have := inv_mem (hn v.1 v.2)
    simpa [mul_assoc] using this
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U' u
  rw [h F g, ho, finsum_mem_singleton, hv, ← mul_assoc]
  exact F.2 v.1 v.2 _

theorem isRightTranslation_unique {u : FiniteAdelicGL₁₁ D} {ψ ψ' : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)}
    (h : IsRightTranslation D U' σ u ψ) (h' : IsRightTranslation D U' σ u ψ') : ψ = ψ' := by
  ext F g
  exact (h F g).trans (h' F g).symm

theorem isRightTranslation_id {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U') : IsRightTranslation D U' σ u (𝟙 _) := fun F g => (F.2 u hu g).symm

theorem isRightTranslation_mul {u v : FiniteAdelicGL₁₁ D} {ψ χ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)}
    (h : IsRightTranslation D U' σ u ψ) (h' : IsRightTranslation D U' σ v χ) : IsRightTranslation D U' σ (u * v) (χ ≫ ψ) := fun F g => by
  show ((ψ.hom (χ.hom F) : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') : FiniteAdelicGL₁₁ D → V) g = _
  rw [h, h', mul_assoc]

theorem cohomologyEnd_comp_apply (ψ χ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (i : ℕ) (x : HcV D U' σ i) :
    CohomologyEndomorphism₂ D U' σ (χ ≫ ψ) i x = CohomologyEndomorphism₂ D U' σ ψ i (CohomologyEndomorphism₂ D U' σ χ i x) := by
  unfold CohomologyEndomorphism₂
  rw [Functor.map_comp]
  rfl

theorem cohomologyEnd_id_apply (i : ℕ) (x : HcV D U' σ i) : CohomologyEndomorphism₂ D U' σ (𝟙 _) i x = x := by
  unfold CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_id]
  rfl

variable (hcc : 1 ≤ cc) {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S)
  (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
include hcc hL hUw hm

theorem exists_isRightTranslation_and_isHecke {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) :
    ∃ ψ, IsRightTranslation D U' σ u ψ ∧ IsDoubleCosetHeckeOperator₃ D U' σ u ψ := by
  obtain ⟨ψ, hψ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw S hL u
  exact ⟨ψ, isRt_of_isHk_of_normalizes (fun x hx => conj_mem hcc hL.1 hUw hm hu hx) hψ, hψ⟩

theorem rightTranslationEigenspace_of_loc (hS : ∀ w, w ∈ S ↔ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) {i : ℕ} {x : HcV D U' σ i}
    (h : ∀ w ∈ S, ∀ g, ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc → ∀ ψ, IsRightTranslation D U' σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) ψ →
      CohomologyEndomorphism₂ D U' σ ψ i x = inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) • x) :
    x ∈ RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) i := by
  suffices H : ∀ T : Finset (RamanujanSelberg.Pl D.K), (∀ w ∈ T, w ∈ S) → ∀ u ∈ LevelSubgroup D n cc,
      (∀ w ∈ S, w ∉ T → atW D w u = 1) → ∀ ψ, IsRightTranslation D U' σ u ψ → CohomologyEndomorphism₂ D U' σ ψ i x = inverseNebentypusValue f u • x by
    simp only [RightTranslationEigenspace, Submodule.mem_iInf]
    intro u hu ψ hψ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    exact H hL.2.1.toFinset (fun w hw => hL.2.1.mem_toFinset.1 hw) u hu
      (fun w hw hw' => (hw' (hL.2.1.mem_toFinset.2 hw)).elim) ψ hψ
  intro T
  induction T using Finset.induction with
  | empty =>
    intro _ u hu hu1 ψ hψ
    have hU : u ∈ U' := by
      rw [ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1]
      intro w
      by_cases hw : w ∈ S
      · rw [hu1 w hw (Finset.notMem_empty _)]; exact one_mem _
      · rw [hL.2.2.1 w hw, ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
        exact ArtinGaloisProofs.GenEigenspaceTensorSums.mem_integralGL_of_inLocalLevelSubgroup ((ArtinGaloisProofs.NebentypusLocalLevels.loc_mem_iff hcc w _).1 (loc_component_mem_levelSubgroup (Uw := Uw) hcc hUw hm hu w))
    have h1 : invNebentypusAtPoint f u = 1 := by
      refine (invNebentypusAtPoint_off u fun v hv => hu1 v ((hS v).2 ?_) (Finset.notMem_empty _)).trans (ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm)
      rcases hv with ⟨q, hq, hov⟩ | ⟨q, hq, hov⟩
      · exact ⟨q, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hq), hov⟩
      · exact ⟨q, Or.inr hq, hov⟩
    rw [isRightTranslation_unique hψ (isRightTranslation_id hU), cohomologyEnd_id_apply]
    simp [inverseNebentypusValue, h1]
  | insert w T hwT ih =>
    intro hT u hu hu1 ψ hψ
    have hl := loc_component_mem_levelSubgroup (Uw := Uw) hcc hUw hm hu w
    set l := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w u) with hldef
    have hu' : l⁻¹ * u ∈ LevelSubgroup D n cc := mul_mem (inv_mem hl) hu
    obtain ⟨ψl, hψl, -⟩ := exists_isRightTranslation_and_isHecke (σ := σ) hcc hL hUw hm hl
    obtain ⟨χ, hχ, -⟩ := exists_isRightTranslation_and_isHecke (σ := σ) hcc hL hUw hm hu'
    have hψ' : IsRightTranslation D U' σ u (χ ≫ ψl) := by
      have := isRightTranslation_mul hψl hχ
      rwa [mul_inv_cancel_left] at this
    have hx' : CohomologyEndomorphism₂ D U' σ χ i x = inverseNebentypusValue f (l⁻¹ * u) • x := by
      refine ih (fun v hv => hT v (Finset.mem_insert_of_mem hv)) _ hu' (fun v hv hvT => ?_) χ hχ
      rw [map_mul, map_inv, hldef]
      by_cases e : v = w
      · subst e; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, inv_mul_cancel]
      · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e, inv_one, one_mul, hu1 v hv (by simp [e, hvT])]
    rw [isRightTranslation_unique hψ hψ', cohomologyEnd_comp_apply, hx', map_smul, h w (hT w (Finset.mem_insert_self _ _)) _ hl ψl hψl, smul_smul]
    congr 1
    have := hm l hl (l⁻¹ * u) hu'
    rw [mul_inv_cancel_left] at this
    simp only [inverseNebentypusValue, this, _root_.mul_inv_rev, Units.val_mul, map_mul, hldef]

end rt
end ArtinGaloisProofs.GenEigenspaceTensorSums
