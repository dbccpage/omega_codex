import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.Places

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionLocalPoints
open scoped IntermediateField Cardinal

theorem mem_of_adjoin {k L : Type} [Field k] [Field L] [Algebra k L] {s : Set L} (T : Subfield L) (hs : s ⊆ T)
    (hk : ∀ a, algebraMap k L a ∈ T) {x : L} (hx : x ∈ IntermediateField.adjoin k s) : x ∈ T :=
  (IntermediateField.adjoin_le_iff (T := T.toIntermediateField hk)).2 hs hx

theorem mem_of_top {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k'] [Algebra k' F']
    {i : F →+* F'} (h : IsConstExt k F k' F' i) (T : Subfield F') (hs : ∀ a, i a ∈ T) (hk : ∀ a, algebraMap k' F' a ∈ T) (x : F') :
    x ∈ T :=
  mem_of_adjoin T (Set.range_subset_iff.2 hs) hk (h.top ▸ IntermediateField.mem_top)

section geo
variable (k F L : Type) [Field k] [Field F] [Field L] [Algebra F L] [Algebra k L]

abbrev comp : IntermediateField k L := IntermediateField.adjoin k (Set.range (algebraMap F L))

instance instAlgebraSubtypeMemIntermediateFieldComp : Algebra F (comp k F L) :=
  ((algebraMap F L).codRestrict (comp k F L) fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩).toAlgebra

instance instIsScalarTowerSubtypeMemIntermediateFieldComp : IsScalarTower F (comp k F L) L := .of_algebraMap_eq fun _ => rfl

variable {k F L} in
theorem eq_top_of (T : IntermediateField k (comp k F L)) (h : ∀ a, algebraMap F _ a ∈ T) : T = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have : comp k F L ≤ IntermediateField.lift T := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun a =>
    (IntermediateField.mem_lift (algebraMap F (comp k F L) a)).2 (h a))
  exact (IntermediateField.mem_lift x).1 (this x.2)

variable (k₀ : Type) [Field k₀] [Algebra k₀ k] [Algebra k₀ F] [Algebra k₀ L] [IsScalarTower k₀ k L] [IsScalarTower k₀ F L]

instance instIsScalarTowerSubtypeMemIntermediateFieldComp_1 : IsScalarTower k₀ F (comp k F L) := .of_algebraMap_eq fun a => Subtype.ext (IsScalarTower.algebraMap_apply k₀ F L a)

variable {k₀ F} in
theorem transcendental_comp [Algebra.IsAlgebraic k₀ k] {t : F} (ht : Transcendental k₀ t) :
    Transcendental k (algebraMap F (comp k F L) t) :=
  ((transcendental_algebraMap_iff (algebraMap F (comp k F L)).injective).2 ht).extendScalars k

variable {k₀ F} in
theorem constExt_comp [Algebra.IsAlgebraic k₀ k] (hF : IsCurve k₀ F) : IsConstExt k₀ F k (comp k F L) (algebraMap F _) := by
  obtain ⟨t, ht, -⟩ := hF.finite
  exact ⟨fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply], ⟨t, transcendental_comp k L ht⟩,
    eq_top_of _ fun a => IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
end geo

section main
variable {K F L Kb k F' L' kb : Type} [Field K] [Field F] [Field L] [Field Kb] [Field k] [Field F'] [Field L'] [Field kb]
  [CharZero K] [IsAlgClosed Kb] [IsAlgClosed kb] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  [Algebra K Kb] [Algebra Kb L] [IsScalarTower K Kb L] [Algebra.IsAlgebraic K Kb]
  [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L']
  [Algebra k kb] [Algebra kb L'] [IsScalarTower k kb L'] [Algebra.IsAlgebraic k kb] [Algebra K k] [Algebra Kb kb]

theorem constExt_unr (hB : B) (hU : U) (hC : ConstExt) (hk : #kb ≤ 𝔠) (hF : IsCurve K F) {i : F →+* F'} (hi : IsConstExt K F k F' i)
    (hL : IsUnr K F ∅ L) (hL' : IsUnr k F' ∅ L') (u : L →+* L') (hu : ∀ a, u (algebraMap F L a) = algebraMap F' L' (i a))
    (hu' : ∀ a, u (algebraMap Kb L a) = algebraMap kb L' (algebraMap Kb kb a)) : IsConstExt Kb L kb L' u := by
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have hm (x : comp Kb F L) : u x ∈ comp kb F' L' :=
    mem_of_adjoin ((comp kb F' L').toSubfield.comap u) (Set.range_subset_iff.2 fun a => by
      change u _ ∈ comp kb F' L'
      rw [hu]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (fun a => by
      change u _ ∈ comp kb F' L'
      rw [hu']; exact algebraMap_mem _ _) x.2
  let i₁ : comp Kb F L →+* comp kb F' L' := (u.comp (algebraMap _ L)).codRestrict _ hm
  have hi₁ (a : F) : i₁ (algebraMap F _ a) = algebraMap F' _ (i a) := Subtype.ext (hu a)
  have h1 : IsConstExt Kb (comp Kb F L) kb (comp kb F' L') i₁ := by
    obtain ⟨t, ht⟩ := hi.free
    refine ⟨fun a => Subtype.ext (hu' a), ⟨algebraMap F _ t, hi₁ t ▸ transcendental_comp kb L' ht⟩, eq_top_of _ fun y => ?_⟩
    refine mem_of_top hi ((IntermediateField.adjoin kb (Set.range i₁)).toSubfield.comap (algebraMap F' _)) (fun a => ?_) (fun a => ?_) y
    · exact IntermediateField.subset_adjoin _ _ ⟨_, hi₁ a⟩
    · change algebraMap F' _ _ ∈ IntermediateField.adjoin kb (Set.range i₁)
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k kb]
      exact algebraMap_mem _ _
  refine (hB Kb (comp Kb F L) L kb (comp kb F' L') L' ∅ i₁ u hk (hC.curve K F Kb _ _ hF (constExt_comp Kb L hF)).1 Set.finite_empty
    (by simp) h1 ?_ ?_ rfl).1
  · simpa using hU.tower K F Kb (comp Kb F L) L ∅ hL
  · simpa using hU.tower k F' kb (comp kb F' L') L' ∅ hL'

theorem trdeg_eq_one [Algebra.IsAlgebraic F L] (hF : IsCurve K F) : Algebra.trdeg Kb L = 1 := by
  obtain ⟨t, ht, -⟩ := hF.finite
  have h0 : Transcendental K (algebraMap F L t) := (transcendental_algebraMap_iff (algebraMap F L).injective).2 ht
  have h1 : Transcendental Kb (algebraMap F L t) := h0.extendScalars Kb
  have h2 := hF.isAlgebraic_adjoin h0
  have h3 : IsTranscendenceBasis K ![algebraMap F L t] := by
    refine (algebraicIndependent_iff_transcendental.2 h0).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Matrix.range_cons_empty]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 h2
  have h4 := trdeg_add_eq K Kb (A := L)
  rw [trdeg_eq_zero, zero_add, ← h3.cardinalMk_eq_trdeg] at h4
  simpa using h4

theorem continuous_of_stab {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* (L ≃ₐ[F] L))
    (h : ∀ x, ∀ᶠ g in nhds 1, f g x = x) : Continuous f := by
  refine continuous_of_continuousAt_one f (continuousAt_def.2 fun s hs => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨M, _, hM⟩ := hs
  let b := Module.finBasis F M
  filter_upwards [Filter.eventually_all.2 fun n => h (b n)] with g hg
  refine hM ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
  exact LinearMap.congr_fun (b.ext (f₁ := (f g).toLinearMap ∘ₗ M.val.toLinearMap) (f₂ := M.val.toLinearMap) hg) ⟨x, hx⟩

theorem eventually_fix {G : Type} [Group G] [TopologicalSpace G] [Algebra.IsAlgebraic F L] (f : G →* (L ≃ₐ[F] L))
    (h : Continuous f) (x : L) : ∀ᶠ g in nhds 1, f g x = x :=
  ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage h).mem_nhds (by simp)

theorem exists_section [Algebra.IsAlgebraic F L] (hC : ConstExt) (hF : IsCurve K F) {i : F →+* F'} (hi : IsConstExt K F k F' i)
    {u : L →+* L'} (hu : ∀ a, u (algebraMap F L a) = algebraMap F' L' (i a)) (hc : IsConstExt Kb L kb L' u)
    (s : (kb ≃ₐ[k] kb) →ₜ* (L ≃ₐ[F] L)) (hs : ∀ σ a, u (s σ (algebraMap Kb L a)) = algebraMap kb L' (σ (algebraMap Kb kb a))) :
    ∃ s' : (kb ≃ₐ[k] kb) →ₜ* (L' ≃ₐ[F'] L'), (∀ σ a, s' σ (algebraMap kb L' a) = algebraMap kb L' (σ a)) ∧ ∀ σ x, s' σ (u x) = u (s σ x) := by
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  have hd := (hC.disjoint Kb L kb L' u (trdeg_eq_one hF) (fun a ha => minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))) hc).2.1 L'
  have ex (σ : kb ≃ₐ[k] kb) : ∃ g : L' →+* L', (∀ a, g (algebraMap kb L' a) = algebraMap kb L' (σ a)) ∧ ∀ x, g (u x) = u (s σ x) := by
    obtain ⟨t, ht⟩ := hc.free
    obtain ⟨g, ⟨h1, h2⟩, -⟩ := hd (u.comp (s σ : L →+* L)) ((algebraMap kb L').comp (σ : kb →+* kb)) (hs σ) ⟨(s σ).symm t, by
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.apply_symm_apply]
      let e : kb →+* ((algebraMap kb L').comp (σ : kb →+* kb)).fieldRange :=
        (algebraMap kb L').codRestrict _ fun a => ⟨σ.symm a, by simp⟩
      refine ht.ringHom_of_comp_eq e (RingHom.id L') ?_ Function.injective_id rfl
      rintro ⟨_, a, rfl⟩
      exact ⟨σ a, rfl⟩⟩
    exact ⟨g, fun a => RingHom.congr_fun h2 a, fun a => RingHom.congr_fun h1 a⟩
  choose g g1 g2 using ex
  have ext (f f' : L' →+* L') (h1 : ∀ a, f (u a) = f' (u a)) (h2 : ∀ a, f (algebraMap kb L' a) = f' (algebraMap kb L' a)) : f = f' :=
    RingHom.ext (mem_of_top hc (f.eqLocusField f') h1 h2)
  have gF (σ) (y : F') : g σ (algebraMap F' L' y) = algebraMap F' L' y := by
    refine mem_of_top hi (((g σ).comp (algebraMap F' L')).eqLocusField (algebraMap F' L')) (fun a => ?_) (fun a => ?_) y
    · change g σ (algebraMap F' L' _) = _
      rw [← hu, g2, AlgEquiv.commutes]
    · change g σ (algebraMap F' L' _) = _
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k kb, g1, AlgEquiv.commutes]
  have one : g 1 = RingHom.id _ := ext _ _ (fun a => by simp [g2]) fun a => by simp [g1]
  have mul (σ τ) : g (σ * τ) = (g σ).comp (g τ) := ext _ _ (fun a => by simp [g2]) fun a => by simp [g1]
  have sur (σ) : Function.Surjective (g σ) := fun y => ⟨g σ⁻¹ y, by rw [← RingHom.comp_apply, ← mul, mul_inv_cancel, one]; rfl⟩
  let f : (kb ≃ₐ[k] kb) →* (L' ≃ₐ[F'] L') := MonoidHom.mk'
    (fun σ => AlgEquiv.ofBijective { g σ with commutes' := gF σ } ⟨(g σ).injective, sur σ⟩)
    fun σ τ => AlgEquiv.ext fun x => RingHom.congr_fun (mul σ τ) x
  refine ⟨⟨f, continuous_of_stab f ?_⟩, g1, g2⟩
  let T : Subfield L' :=
    { carrier := {x | ∀ᶠ σ in nhds 1, g σ x = x}
      mul_mem' := fun ha hb => by filter_upwards [ha, hb] with σ h1 h2; rw [map_mul, h1, h2]
      add_mem' := fun ha hb => by filter_upwards [ha, hb] with σ h1 h2; rw [map_add, h1, h2]
      one_mem' := .of_forall fun σ => map_one _
      zero_mem' := .of_forall fun σ => map_zero _
      neg_mem' := fun ha => by filter_upwards [ha] with σ h1; rw [map_neg, h1]
      inv_mem' := fun a ha => by filter_upwards [ha] with σ h1; rw [map_inv₀, h1] }
  refine mem_of_top hc T (fun a => ?_) fun a => ?_
  · filter_upwards [eventually_fix s.toMonoidHom s.continuous a] with σ h
    rw [g2]; exact congrArg u h
  · filter_upwards [eventually_fix (MonoidHom.id (kb ≃ₐ[k] kb)) continuous_id a] with σ h
    rw [g1]; exact congrArg _ h

end main
end SectionsAndComplements.FunctionField₂.SectionLocalPoints
