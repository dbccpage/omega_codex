import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TraceIdentity

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology FreeAbelianGroup ProPGrothendieck.IR ProPGrothendieck.IR.J2
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
theorem lefschetz_integral_sum_of_intersection (pa : IntersectionNumbers) : LefschetzNumbersIntegralSum := by
  intro p hp Y k U N hk e o
  classical
  obtain ⟨h, x, l, sf, b⟩ := exists_surface_generators_dual_basis Y e.1
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen e.1).isCompact
  have : MeasureValuedCocycles.Pf U := {}
  have pro (W : Subgroup U) (n : IsOpen (W : Set U)) : ∃ j, W.index = p ^ j := by
    obtain ⟨j, w⟩ := Y.pro ⟨W.map U.subtype, e.1.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype W).symm.trans w))).imp fun _ => And.right
  have P : isOneRelatorPresentation p (FreeGroup.lift x) (rel (.of ∘ .inl) (.of ∘ .inr)) := ⟨fun y => SurfaceGroupOuterActions.M.mk_dense (fun W n _ => pro W n) sf (FreeGroup.lift x).range.topologicalClosure (Subgroup.isClosed_topologicalClosure _)
    (fun i => Subgroup.le_topologicalClosure _ ⟨.of i, by cases i <;> simp⟩) y, (ProSigmaSurfaceGroups.map_surfaceRel _ _ _).trans (by simpa [Function.comp_def] using sf.2.1), fun W => pro _ W.isOpen, fun D _ _ d μ z => by
      obtain ⟨t, ⟨a, u, v⟩, -⟩ := sf.2.2 D d _ _ ((ProSigmaSurfaceGroups.map_surfaceRel μ _ _).symm.trans z)
      exact ⟨t, a, FreeGroup.ext_hom _ _ (by
        rintro (i | i)
        exacts [by simpa using congrFun u i, by simpa using congrFun v i])⟩⟩
  let v : U →* U := (k.toMonoidHom.comp U.subtype).codRestrict U fun y => (e.2 y).2 y.2
  have cv : Continuous v := (hk.1.comp continuous_subtype_val).subtype_mk _
  obtain ⟨D, hD⟩ := exists_fox_derivative (I := Fin h ⊕ Fin h)
  obtain ⟨κ, F, w, m, h1, h2⟩ := foxDerivativeLimit_key P hD v
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := U) (o.preimage continuous_subtype_val) N.one_mem
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  choose J hJ using fun i j => exists_tendsto_lift_rmS (p := p) M.toSubgroup (FreeGroup.lift x) F fun z => D (w z i) j
  obtain ⟨μ, hμ⟩ := exists_tendsto_lift_rmS (p := p) M.toSubgroup (FreeGroup.lift x) F m
  have hε : rmS p (1 : U → ℂ_[p]) μ = 1 := by
    obtain ⟨I, hI⟩ := pa p Y
    obtain ⟨i1, -, i3, -, i5⟩ := hI U e.1
    obtain ⟨u, hu⟩ := i5 h _ _ sf
    let i : Fin h ⊕ Fin h := .inl ⟨0, by have := sf.1; omega⟩
    obtain ⟨y, my, ey⟩ := (i1 _).1 (b.1 i).1
    have a1 := (i1 _).2 ⟨y, my, rfl⟩
    have a2 := (i1 _).2 ⟨_, (x i).2, rfl⟩
    have one : I U y (x i) = 1 := by simpa [ey] using (b.1 i).2.2 i
    have t y z : I U y (k z) = I U (k⁻¹ y) z := by simpa using i3 k 1 hk e (k⁻¹ y) z
    have e1 := (hu y (x i)).symm.trans one
    have e2 := (hu (k⁻¹ y) (k⁻¹ (x i))).symm.trans ((t _ _).symm.trans (by simpa using one))
    rw [← Units.eq_inv_mul_iff_mul_eq] at e1 e2
    refine relator_multiplier_limit_eq_one hD rfl P.2.1 h1 h2 (l := fun s => zC p (I U y s)) (l' := fun s => zC p (I U (x i) s)) (SurfaceActionWeightCriterion.continuous_zC.comp (a1.1.comp continuous_subtype_val)) (SurfaceActionWeightCriterion.continuous_zC.comp (a2.1.comp continuous_subtype_val))
      (fun s t => by rw [← map_add, ← a1.2.2 _ s.2 _ t.2]; rfl) (fun s t => by rw [← map_add, ← a2.2.2 _ s.2 _ t.2]; rfl) (ω := zC p (u⁻¹ : ℤ_[p]ˣ)) ((u⁻¹).isUnit.map _).ne_zero ?_ ?_ (hμ 1 fun _ _ _ => rfl)
    · simpa using congrArg (zC p) e1
    · simpa [v, t] using congrArg (zC p) e2
  refine ⟨.single 1 1 - ∑ i, J i i + μ, fun O le n f y my => ?_⟩
  obtain ⟨h', x', l', sf', b'⟩ := exists_surface_generators_dual_basis Y f.1
  have := (Subgroup.normal_subgroupOf_iff_le_normalizer n.1).2 n.2
  have c := O.isClosed_of_isOpen f.1
  rw [b'.tr (k := conj y * k) ((hasMultiplier_conj_one y).1.comp hk.1) ((n.ke f.1 my).mul f), Matrix.trace, map_sum]
  refine trace_identity_fixed_point_count (O := O.subgroupOf U) cv (fun y => f.2 y) ⟨y, my⟩ (f.1.preimage continuous_subtype_val) hD rfl P.1 P.2.1 h1 h2 (fun i j g a => hJ i j g fun y n m => a y n (le (hM m))) (fun g a => hμ g fun y n m => a y n (le (hM m))) hε
    (l := fun a s => zC p (l' a s)) (x := fun a => ⟨x' a, n.1 (x' a).2⟩) (fun a => ⟨SurfaceActionWeightCriterion.continuous_zC.comp ((b'.1 a).1.1.comp continuous_subtype_val), fun s u t v => (congrArg (zC p) ((b'.1 a).1.2.2 _ u _ v)).trans (map_add _ _ _), (x' a).2,
      fun c => (congrArg (zC p) ((b'.1 a).2.2 c)).trans (by simp [apply_ite])⟩) (fun g cg a s u => ?_) ?_
  · let G (y : Y.Q) := if m : y ∈ O then g ⟨y, n.1 m⟩ else 0
    have e (y : O) : G y = g ⟨y, n.1 y.2⟩ := dif_pos y.2
    have := b'.2 G ⟨continuousOn_univ.1 (Set.union_compl_self (O : Set Y.Q) ▸ (continuousOn_iff_continuous_domRestrict.2 ((cg.comp (continuous_subtype_val.subtype_mk fun y : O => n.1 y.2)).congr (g := fun y : O => G y) fun y => (e y).symm)).union_of_isClosed
      (continuousOn_const.congr fun y m => dif_neg m) c f.1.isClosed_compl), fun y m => dif_neg m, fun y s z t => (e (⟨y, s⟩ * ⟨z, t⟩)).trans ((a ⟨y, n.1 s⟩ s ⟨z, n.1 t⟩ t).trans (congrArg₂ _ (e ⟨y, s⟩).symm (e ⟨z, t⟩).symm))⟩ s
    exact (e ⟨s, u⟩).symm.trans (this.trans (Finset.sum_congr rfl fun a _ => congrArg _ (e _)))
  · have r1 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).2 h _ ⟨e.1, x, fun _ => rfl, sf⟩).1
    have r2 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h' _ ⟨f.1, x', fun _ => rfl, sf'⟩).1
    rw [← Subgroup.relIndex_mul_index n.1] at r2
    rw [Fintype.card_sum, Fintype.card_fin, r1, r2, Subgroup.relIndex]
    ring
end ProPGrothendieck.SO.C
