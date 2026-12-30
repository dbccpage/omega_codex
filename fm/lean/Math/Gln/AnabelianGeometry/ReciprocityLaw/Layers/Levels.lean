import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open NumberField Matrix

section levels
variable {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem isOpenMap_proj (X : Extension K) : IsOpenMap X.proj :=
  X.proj.isOpenMap_of_sigmaCompact X.surjective X.continuous

theorem exists_level (X : Extension K) (R : OpenSubgroup X.E) : ∃ Y : X.Level, Y.R = R := by
  have ho : IsOpen (R.toSubgroup.map X.proj : Set (GaloisGroup K)) := X.isOpenMap_proj _ R.isOpen
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField K (AlgebraicClosure K),
      L.fixingSubgroup = R.toSubgroup.map X.proj :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ ho⟩⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (hL ▸ ho)
  have : NumberField L := .of_module_finite K L
  have : IsAlgClosure L (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  let τ := IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)
  let e : R.toSubgroup.map X.proj ≃* GaloisGroup L :=
    (MulEquiv.subgroupCongr hL.symm).trans (L.fixingSubgroupEquiv.trans τ.autCongr)
  exact ⟨{
    R, L
    τ := τ.symm.restrictScalars K
    proj := e.toMonoidHom.comp (X.proj.subgroupMap R.toSubgroup)
    surjective := e.surjective.comp (X.proj.subgroupMap_surjective _)
    proj_apply := fun _ _ => τ.symm_apply_apply _ }, rfl⟩

theorem exists_level_geom (X : Extension K) (O : OpenSubgroup X.Δ) :
    ∃ Y : X.Level, ∀ x : X.Δ, (x : X.E) ∈ Y.R ↔ x ∈ O := by
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 O.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (hUO.ge O.one_mem)
  obtain ⟨Y, hY⟩ := X.exists_level ⟨O.toSubgroup.map X.Δ.subtype ⊔ N.toSubgroup,
    Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  refine ⟨Y, fun x => ?_⟩
  rw [hY]
  refine ⟨fun hx => ?_, fun hx => Subgroup.mem_sup_left ⟨x, hx, rfl⟩⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 hx
  rw [eq_inv_mul_of_mul_eq h] at hn
  have : y⁻¹ * x ∈ O := hUO.le (hN hn)
  simpa using O.mul_mem hy this

omit [NumberField K] in
theorem Level.isOpenMap_proj (Y : X.Level) : IsOpenMap Y.proj := Y.toExtension.isOpenMap_proj

theorem Level.isOpenEmbedding_restrict (Y : X.Level) : Topology.IsOpenEmbedding Y.restrict := by
  have hq : IsOpenQuotientMap Y.proj := ⟨Y.surjective, Y.continuous_proj, Y.isOpenMap_proj⟩
  have h : Y.restrict ∘ Y.proj = X.proj ∘ Subtype.val := funext Y.restrict_proj
  refine .of_continuous_injective_isOpenMap ?_ Y.restrict_injective ?_
  · rw [← hq.continuous_comp_iff, h]
    exact X.continuous.comp continuous_subtype_val
  · rw [hq.isOpenMap_iff, h]
    exact X.isOpenMap_proj.comp Y.R.isOpen.isOpenMap_subtype_val

omit [NumberField K] in
theorem Level.mem_map_proj (Y : X.Level) (σ : GaloisGroup K) : σ ∈ Y.R.toSubgroup.map X.proj ↔
    ∀ x : Y.L, σ (Y.τ (algebraMap _ _ x)) = Y.τ (algebraMap _ _ x) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨r, hr, rfl⟩ x
    rw [← Y.proj_apply ⟨r, hr⟩, AlgEquiv.commutes]
  · obtain ⟨r, hr⟩ := Y.surjective
      (.ofRingEquiv (f := (Y.τ.trans (σ.trans Y.τ.symm)).toRingEquiv) fun x => by simp [h])
    refine ⟨r, r.2, AlgEquiv.ext (Y.τ.surjective.forall.2 fun x => ?_)⟩
    rw [← Y.proj_apply, hr]
    exact Y.τ.apply_symm_apply _

omit [NumberField K] in
theorem Level.exists_algebra {Y Y' : X.Level} (h : Y'.R ≤ Y.R) :
    ∃ (_ : Algebra Y.L Y'.L) (τ : AlgebraicClosure Y'.L ≃ₐ[Y.L] AlgebraicClosure Y.L),
      IsScalarTower K Y.L Y'.L ∧ (∀ x, Y.τ (τ x) = Y'.τ x) ∧
      ∀ (r : Y'.R) x, τ (Y'.proj r x) = Y.proj ⟨r, h r.2⟩ (τ x) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : AlgebraicClosure Y'.L ≃ₐ[K] AlgebraicClosure Y.L,
    ∀ x, Y.τ (τ x) = Y'.τ x := ⟨Y'.τ.trans Y.τ.symm, by simp⟩
  have hproj (r : Y'.R) (x) : τ (Y'.proj r x) = Y.proj ⟨r, h r.2⟩ (τ x) :=
    Y.τ.injective (by rw [hτ, Y.proj_apply, Y'.proj_apply, hτ])
  let i := IsScalarTower.toAlgHom K Y'.L (AlgebraicClosure Y'.L)
  let j := τ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K Y.L (AlgebraicClosure Y.L))
  have hj (x) : j x ∈ i.range := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Y'.L) _).2 <|
    Y'.surjective.forall.2 fun r => τ.injective (by simp [hproj, j])
  obtain ⟨f, hf⟩ : ∃ f : Y.L →ₐ[K] Y'.L, ∀ x, i (f x) = j x :=
    ⟨(AlgEquiv.ofInjectiveField i).symm.toAlgHom.comp (j.codRestrict _ hj), fun x =>
      congrArg Subtype.val ((AlgEquiv.ofInjectiveField i).apply_symm_apply ⟨_, hj x⟩)⟩
  let _ := f.toAlgebra
  exact ⟨inferInstance, .ofRingEquiv (f := τ.toRingEquiv) fun x => τ.eq_symm_apply.1 (hf x),
    .of_algHom f, hτ, hproj⟩

end levels

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
