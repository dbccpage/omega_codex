import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.FiniteOrbits₃ (HasFiniteCyclicOrbit)
open ProPGrothendieck.SO.C (Ke_of_Cr isForm_comp_of_isOpenInvariant Ho_of_mem_span proP_surfaceGroup exists_surface_generators_dual_basis exists_Cr_subset_of_isOpen Ho_indicator_and_eq_zero_of_restrict hasMultiplier_conj_one)
theorem exists_open_trivial_on_frattini_quotient {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] {α : E →* MulAut Y.Q} [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (s0 : ∃ N : OpenSubgroup Y.Q, ∀ κ : MulAut Y.Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ N) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ)
    (cα : Continuous fun z : E × Y.Q => α z.1 z.2) : ∃ V : OpenNormalSubgroup E, ∀ q, ∀ u ∈ V, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (MulAut.conj q * α u) := by
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  obtain ⟨N, hN⟩ := s0
  have ev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e (q : Y.Q) => q⁻¹ * α e q ∈ N) fun q _ =>
    ((continuous_snd.inv.mul cα).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one
  obtain ⟨W, sW, oW, mW⟩ := mem_nhds_iff.1 ev
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW mW
  refine ⟨V, fun q u m => ⟨(hasMultiplier_conj_one q).1.comp (cP u), fun _ => Iff.rfl, fun x _ => ?_⟩⟩
  obtain ⟨v, -, k⟩ := (hN _ (cP u) fun x => sW (hV m) x trivial).2.2 x trivial
  refine ⟨v, trivial, fun f z => ?_⟩
  have a := (z.2.2.2 (q * α u x * q⁻¹) trivial q trivial).2
  have b := (z.2.2.2 q trivial (α u x) trivial).2
  rw [inv_mul_cancel_right, b, k f z] at a
  rw [MulAut.mul_apply, MulAut.conj_apply]
  simp only [Pi.one_apply] at a
  linear_combination -a
theorem exists_irreducible_layer_over_top (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (tf : IrreducibleLayersOfThisForm) {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (s0 : ∃ N : OpenSubgroup Y.Q, ∀ κ : MulAut Y.Q, Continuous κ → (∀ u, u⁻¹ * κ u ∈ N) → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ) {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (α : E →* MulAut Y.Q) (cα : Continuous fun z : E × Y.Q => α z.1 z.2)
    (iG : MulAut.conj.range ≤ α.range) (nf : ∀ z, HasFiniteCyclicOrbit α z → z = 1) (U₀ : Subgroup Y.Q) (cr : IsOpenCharacteristicSubgroup U₀) (ns : ¬ VirtuallySolubleAction.IsVirtuallySolubleOn α.range {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U₀ l}) : ∃ O, IsOpenCharacteristicSubgroup O ∧ SubgroupPairLayerCondition p ⊤ O ∧ ActsIrreduciblyOnLayer p (IR.cs α.range) O := by
  have cP : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have pp := proP_surfaceGroup Y
  have n2 : ∀ k ∈ (MulAut.conj (G := Y.Q)).range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(hasMultiplier_conj_one q).1, fun l m _ _ => by simp [om]⟩
  have cR : ∀ k ∈ α.range, Continuous k := by
    rintro _ ⟨e, rfl⟩
    exact cP e
  have nd : ∀ x, ¬ VirtuallySolubleAction.HoldsForPowersOnAllLayers p α.range x := fun x n => by
    obtain ⟨N, hN⟩ := fn p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf le_rfl n2 _ iG cR x n
    exact n.1 (nf x ((isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e (q : Y.Q) => (α e q)⁻¹ * q ∈ N) fun q _ =>
      ((cα.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one).mono fun e t => hN _ ⟨e, rfl⟩ fun q => t q trivial))
  have cn : (MulAut.conj (G := Y.Q)).range.Normal := ⟨by
    rintro _ ⟨q, rfl⟩ s
    exact ⟨s q, MulEquiv.ext fun x => by simp [MulAut.conj_apply]⟩⟩
  have iN : ((MulAut.conj (G := Y.Q)).range.comap α).Normal := cn.comap α
  obtain ⟨V, hV⟩ := exists_open_trivial_on_frattini_quotient s0 cα
  have vn := V.isNormal'
  obtain ⟨R, hR⟩ : ∃ R : Subgroup E, R = (MulAut.conj (G := Y.Q)).range.comap α ⊔ V.toSubgroup := ⟨_, rfl⟩
  have rn : R.Normal := hR ▸ inferInstance
  have ro : IsOpen (R : Set E) := hR ▸ Subgroup.isOpen_mono le_sup_right V.toOpenSubgroup.isOpen
  have ri : R.index ≠ 0 := have := R.quotient_finite_of_isOpen ro; Subgroup.index_ne_zero_of_finite
  have sm : ∀ e ∈ R, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (α e) := fun e m => by
    rw [hR, ← SetLike.mem_coe, Subgroup.mul_normal] at m
    obtain ⟨i, ⟨q, hq⟩, u, w, rfl⟩ := m
    rw [map_mul, ← hq]
    exact hV q u w
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen ro).isCompact
  have rg : (α.comp R.subtype).range = R.map α := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have n1 : MulAut.conj.range ≤ R.map α := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨e, he⟩ := iG ⟨q, rfl⟩
    exact ⟨e, hR ▸ Subgroup.mem_sup_left ⟨q, he.symm⟩, he⟩
  have nm : α.range ≤ Subgroup.normalizer (R.map α : Set _) := by
    rw [MonoidHom.range_eq_map, ← R.normalizer_eq_top]
    exact Subgroup.le_normalizer_map α
  have ag {T} (t : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T) : T p Y.Q (R.map α) :=
    rg ▸ t p Y.Q Y.g Y.a Y.b _ Y.odd pp Y.sf le_rfl n2 R (α.comp R.subtype) (cα.comp (continuous_subtype_val.prodMap continuous_id)) fun e => sm e e.2
  unfold IrreducibleLayersOfThisForm VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at tf
  have r2 : (R.map α).relIndex α.range ≠ 0 := fun z => by
    rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap] at z
    have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z
    rw [Subgroup.relIndex_top_right] at this
    exact ri this
  obtain ⟨O, c, fk, ψ, c1, n, w⟩ := ag tf U₀ n1 cr _ (R.map_le_range α) cR nm nd fun ⟨K, le, d, i, h⟩ => ns ⟨K, le.trans (R.map_le_range α), d, Subgroup.relIndex_ne_zero_trans i r2, h⟩
  exact ⟨O, c, fk, ψ, c1, n, fun W a b d => w W a b fun k ⟨⟨_, ⟨κ, m, rfl⟩, e⟩, f⟩ => d k ⟨⟨_, ⟨κ, R.map_le_range α m, rfl⟩, e⟩, f⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
