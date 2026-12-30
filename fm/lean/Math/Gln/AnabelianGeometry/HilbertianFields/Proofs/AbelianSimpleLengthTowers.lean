import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open IntermediateField

theorem hilbertianAbelianSimpleLength_of_generalizedDerivedSeries (tie : HilbertianFields.HilbertianOfTied) (stp : HilbertianFields.TiedOfGeneralizedDerivedSeries) (stf : HilbertianFields.GeneralizedDerivedFixesCompositum) (dnm : HilbertianFields.GeneralizedDerivedSubgroupNormal) (gal : HilbertianFields.GaloisGroupCompactOpenStabilizers) : HilbertianFields.HilbertianAbelianSimpleLength := by
  intro K E _ _ _ _ F n M _ hK hF hM h0
  obtain ⟨cpt, op⟩ := gal K E
  have nB : (F 0).fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois (F 0)).2 inferInstance
  have cB := InfiniteGalois.fixingSubgroup_isClosed (F 0)
  have ind : ∀ i ≤ n, IsClosed ((closedGeneralizedDerivedSubgroup^[i] (F 0).fixingSubgroup : Subgroup Gal(E/K)) : Set Gal(E/K)) ∧
      (closedGeneralizedDerivedSubgroup^[i] (F 0).fixingSubgroup).Normal ∧ closedGeneralizedDerivedSubgroup^[i] (F 0).fixingSubgroup ≤ (F i).fixingSubgroup := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨cB, nB, le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨c, nn, le⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨-, c', n'⟩ := dnm.2 _ _ c
      refine ⟨c', n' nn, fun g hg => ?_⟩
      have := stf K E (F i) _ c le hg
      rw [IntermediateField.mem_fixingSubgroup_iff] at this ⊢
      exact fun x hx => this x (hF i (by omega) hx)
  refine tie K E M hK ?_
  by_cases mv : MovesSomePoint (F 0).fixingSubgroup (M : Set E)
  · refine stp _ _ _ _ n (fun x => (op x).1) cB mv ?_
    rintro ⟨b, hb, x, hx, ne⟩
    exact ne ((IntermediateField.mem_fixingSubgroup_iff _ _).1 ((ind n le_rfl).2.2 hb) x (hM hx))
  · have le : M ≤ F 0 := fun x hx => by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (F 0), IntermediateField.mem_fixedField_iff]
      intro g hg
      by_contra ne
      exact mv ⟨g, hg, x, hx, ne⟩
    have b0 : F 0 = ⊥ := h0.resolve_left (not_not.2 le)
    refine ⟨∅, ∅, fun y hy => absurd hy (Finset.notMem_empty y), fun x hx a _ _ => ?_⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 (b0 ▸ le hx)
    exact a.commutes c

end HilbertianFields.HilbertianProofs
