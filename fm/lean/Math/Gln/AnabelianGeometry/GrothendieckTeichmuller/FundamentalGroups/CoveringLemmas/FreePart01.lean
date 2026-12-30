import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

theorem fibre_free_of (hFrD : FreenessFact2) (hFrP : FrP) (hFrV : FrV) (hurwitzStatement : Hur) (hOn : TwistsAndCuspLoopsSingleClass) :
    Fr := by
  intro n a x
  have nd : (List.ofFn (rk (Finite.equivFin (Fin n)) a).symm).Nodup :=
    List.nodup_ofFn.2 (Equiv.injective _)
  obtain ⟨θ, h1, h2⟩ := hurwitzStatement (Fin n) _ (List.finRange n) nd
    ((List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).2 fun i =>
      iff_of_true (List.mem_ofFn.2 ((Equiv.surjective _) i)) (List.mem_finRange i))
  have D := hFrD (Fin n) a x x
  have B := hFrP (Fin n) a x x
  choose u hu eu using fun i => D.surjOn (mem_univ (θ (FreeGroup.of i)))
  have m : ∀ w, FreeGroup.lift u w ∈ DiscretePathClasses x x := fun w => by
    induction w using CompatibilityTheory.FreeGroup.induction_on with
    | C1 => exact ⟨Path.refl x, (discretePathClass_refl_eq_one x).trans (map_one _).symm⟩
    | of i => rw [FreeGroup.lift_apply_of]; exact hu i
    | inv_of i h => rw [map_inv]; exact discretePathClasses_inv_mem h
    | mul v w h k => rw [map_mul]; exact discretePathClasses_mul_mem h k
  have pd : ∀ g ∈ DiscretePathClasses x x, Hat.of g ∈ PathClassesBetween x x := by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩
  have e1 : (fw a).comp (FreeGroup.lift u) = θ.toMonoidHom := by
    ext1 i; simp [eu]
  have e1' : ∀ w, fw a (FreeGroup.lift u w) = θ w := DFunLike.congr_fun e1
  have e2 : FreeGroup.lift (fun i => Hat.of (u i)) = Hat.of.comp (FreeGroup.lift u) := by
    ext1 i; simp
  refine ⟨fun i => Hat.of (u i), fun i => ⟨pd _ (hu i), (isCuspLoop_iff_isConj_generator hFrP hFrV a i x _).2
    ⟨subset_closure (pd _ (hu i)), ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [completionMap_of, eu]; exact MonoidHom.map_isConj _ (h1 i)
  · have e : (List.ofFn fun i => Hat.of (u i)).prod =
        Hat.of (FreeGroup.lift u ((List.finRange n).map FreeGroup.of).prod) := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.ofFn_eq_map]
      congr 2; funext i; simp
    rw [e]
    refine isO_of_freeWord_eq_ordered_prod hFrP hFrV a x _ (subset_closure (pd _ (m _))) ?_
    rw [completionMap_of, e1', h2]
  · rw [← FreeGroup.range_lift_eq_closure, e2]
    ext g
    constructor
    · rintro ⟨w, rfl⟩; exact pd _ (m w)
    · rintro ⟨p, rfl⟩
      refine ⟨θ.symm (fw a (discretePathClass p)), congrArg Hat.of (D.injOn (m _) ⟨p, rfl⟩ ?_)⟩
      rw [e1', θ.apply_symm_apply]
  · rw [e2]
    change BijOn (Hat.map (FreeGroup.lift u)) _ _
    have M : ∀ w, Hat.map (FreeGroup.lift u) w ∈ P x x := fun w =>
      Hat.dense.induction_on w ((P.closed x x).preimage (Hat.map _).continuous) fun w => by
        rw [completionMap_of]; exact subset_closure (pd _ (m w))
    refine ⟨fun w _ => M w, fun v _ w _ e => ?_, fun g hg =>
      ⟨Hat.map θ.symm.toMonoidHom (Hat.map (fw a) g), trivial, B.injOn (M _) hg ?_⟩⟩
    · have := congrArg (fun g => Hat.map θ.symm.toMonoidHom (Hat.map (fw a) g)) e
      have i : θ.symm.toMonoidHom.comp θ.toMonoidHom = MonoidHom.id _ := by ext1 i; simp
      rwa [completionMap_comp _ (fw a), completionMap_comp _ (fw a), e1, completionMap_comp, completionMap_comp, i, completionMap_id, completionMap_id] at this
    · have i : θ.toMonoidHom.comp θ.symm.toMonoidHom = MonoidHom.id _ := by ext1 i; simp
      rw [completionMap_comp _ (fw a), e1, completionMap_comp _ θ.toMonoidHom, i, completionMap_id]

end PadicSections.GrothendieckTeichmullerTheory.T
