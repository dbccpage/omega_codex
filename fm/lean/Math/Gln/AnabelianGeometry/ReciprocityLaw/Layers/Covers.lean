import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Covers
open IntermediateField Topology
open scoped Pointwise

theorem continuous_of_eventually_fixed {G F Ω : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Field F] [Field Ω] [Algebra F Ω] (j : G →* Ω ≃ₐ[F] Ω)
    (h : ∀ x, ∀ᶠ g in 𝓝 1, j g x = x) : Continuous j := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, _, hE⟩ := hs
  let b := Module.finBasis F E
  refine (Filter.eventually_all.2 fun i => h (b i)).mono fun g hg => hE fun x => ?_
  have : (j g).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := b.ext hg
  exact LinearMap.congr_fun this x

variable {k : Type} [Field k] (C : FieldCurve k) (H : OpenSubgroup (C.Ω ≃ₐ[C.F] C.Ω))

def coverField : IntermediateField k C.Ω := (fixedField H.toSubgroup).restrictScalars k

theorem mem_coverField (x : C.Ω) : x ∈ coverField C H ↔ ∀ s ∈ H, s x = x :=
  mem_fixedField_iff H.toSubgroup x

theorem le_coverField : C.F ≤ coverField C H := fun x hx =>
  (mem_coverField C H x).2 fun s _ => s.commutes ⟨x, hx⟩

instance isAlgebraic_coverField : Algebra.IsAlgebraic (coverField C H) C.Ω :=
  inferInstanceAs (Algebra.IsAlgebraic (fixedField H.toSubgroup) C.Ω)

def galoisInclusion : (C.Ω ≃ₐ[coverField C H] C.Ω) →* C.Ω ≃ₐ[C.F] C.Ω where
  toFun s := { s.toRingEquiv with commutes' := fun x => s.commutes ⟨x, le_coverField C H x.2⟩ }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem galoisInclusion_injective : Function.Injective (galoisInclusion C H) := fun _ _ h =>
  AlgEquiv.ext fun x => AlgEquiv.congr_fun h x

theorem continuous_galoisInclusion : Continuous (galoisInclusion C H) :=
  continuous_of_eventually_fixed _ fun x =>
    (stabilizer_isOpen_of_isIntegral (K := coverField C H) x).mem_nhds (one_mem _)

theorem exists_galoisInclusion_eq {s} (hs : s ∈ H) : ∃ t, galoisInclusion C H t = s :=
  ⟨{ s.toRingEquiv with commutes' := fun x => (mem_coverField C H x).1 x.2 s hs }, rfl⟩

def coverCusps : Set (ValuationSubring (coverField C H)) :=
  (fun V : ValuationSubring C.Ω => V.comap (algebraMap (coverField C H) C.Ω)) ''
    {V | V.comap (algebraMap C.F C.Ω) ∈ C.cusps}

theorem comap_mem_coverCusps (V : ValuationSubring C.Ω) :
    V.comap (algebraMap (coverField C H) C.Ω) ∈ coverCusps C H ↔
      V.comap (algebraMap C.F C.Ω) ∈ C.cusps := by
  refine ⟨fun ⟨W, hW, h⟩ => ?_, fun h => ⟨V, h, rfl⟩⟩
  have : W.comap (algebraMap C.F C.Ω) = V.comap (algebraMap C.F C.Ω) :=
    SetLike.ext fun x => SetLike.ext_iff.1 h ⟨x, le_coverField C H x.2⟩
  exact this ▸ hW

variable [CharZero k]

theorem fixingSubgroup_eq : (fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩

theorem finiteDimensional_fixedField : FiniteDimensional C.F (fixedField H.toSubgroup) := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixingSubgroup_eq]
  exact H.isOpen

theorem galoisInclusion_mem (s) : galoisInclusion C H s ∈ H :=
  (fixingSubgroup_eq C H).le fun x => s.commutes ⟨x.1, x.2⟩

theorem isClosedEmbedding_galoisInclusion : IsClosedEmbedding (galoisInclusion C H) :=
  have : IsGalois (coverField C H) C.Ω := inferInstanceAs (IsGalois (fixedField H.toSubgroup) C.Ω)
  (continuous_galoisInclusion C H).isClosedEmbedding (galoisInclusion_injective C H)

theorem finite_coverCusps : (coverCusps C H).Finite := by
  refine (C.finite.biUnion (t := fun v =>
    (fun V : ValuationSubring C.Ω => V.comap (algebraMap (coverField C H) C.Ω)) ''
      {V | V.comap (algebraMap C.F C.Ω) = v}) fun v _ => ?_).subset
    fun _ ⟨V, hV, h⟩ => Set.mem_biUnion hV ⟨V, rfl, h⟩
  obtain h | ⟨V, hV⟩ :=
    Set.eq_empty_or_nonempty {V : ValuationSubring C.Ω | V.comap (algebraMap C.F C.Ω) = v}
  · simp [h]
  have := finiteDimensional_fixedField C H
  refine (Set.finite_range fun φ : fixedField H.toSubgroup →ₐ[C.F] C.Ω =>
    (V.comap φ.toRingHom : ValuationSubring (coverField C H))).subset ?_
  rintro _ ⟨W, hW, rfl⟩
  obtain ⟨s, rfl⟩ := C.exists_smul_eq (hV.trans hW.symm)
  exact ⟨s⁻¹.toAlgHom.comp (fixedField H.toSubgroup).val, SetLike.ext fun x =>
    (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem (g := s) (S := V) (x := x.1)).symm⟩

theorem fg_coverField : (coverField C H).FG := by
  have := finiteDimensional_fixedField C H
  have := essFiniteType_iff.2 C.fg
  exact essFiniteType_iff.1 (Algebra.EssFiniteType.comp k C.F (fixedField H.toSubgroup))

omit [CharZero k] in
theorem trdeg_coverField : Algebra.trdeg k (coverField C H) = 1 := by
  have h := trdeg_add_eq k C.F (A := fixedField H.toSubgroup)
  rw [C.trdeg, trdeg_eq_zero (R := C.F), add_zero] at h
  exact h.symm

variable (hH : ∀ s, ∃ g ∈ C.geometric, s * g ∈ H)

include hH in
theorem constants_coverField : algebraicClosure k (coverField C H) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hx' : IsAlgebraic k (x : C.Ω) := isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 hx)
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C.F) (x : C.Ω)).2 fun s => by
    obtain ⟨g, hg, hs⟩ := hH s
    have := (mem_coverField C H x).1 x.2 _ hs
    rwa [AlgEquiv.mul_apply, (C.mem_geometric g).1 hg _ hx'] at this
  rw [← hy] at hx'
  obtain ⟨c, rfl⟩ := mem_bot.1 (C.constants.le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 hx')))
  exact mem_bot.2 ⟨c, Subtype.ext hy⟩

abbrev cover : FieldCurve k where
  Ω := C.Ω
  F := coverField C H
  fg := fg_coverField C H
  trdeg := trdeg_coverField C H
  constants := constants_coverField C H hH
  algebraic := isAlgebraic_coverField C H
  cusps := coverCusps C H
  finite := finite_coverCusps C H

theorem mem_kernel_cover (hker : C.kernel ≤ H.toSubgroup) (s) :
    s ∈ (cover C H hH).kernel ↔ galoisInclusion C H s ∈ C.kernel := by
  have h : galoisInclusion C H '' {s | ∃ V ∈ (cover C H hH).places,
      V.comap (algebraMap (coverField C H) C.Ω) ∉ coverCusps C H ∧ s ∈ (cover C H hH).inertia V} =
      {s | ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∉ C.cusps ∧ s ∈ C.inertia V} := by
    simp only [comap_mem_coverCusps]
    refine subset_antisymm (Set.image_subset_iff.2 fun _ ht => ht) fun t ht => ?_
    obtain ⟨t, rfl⟩ := exists_galoisInclusion_eq C H
      (hker (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ht)))
    exact ⟨t, ht, rfl⟩
  rw [FieldCurve.kernel.eq_1 C, ← h, ← MonoidHom.map_closure]
  exact Set.ext_iff.1
    ((isClosedEmbedding_galoisInclusion C H).isInducing.closure_eq_preimage_closure_image _) s

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Covers

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open Layers.Covers

section conj
variable {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K}

abbrev Model.conj (M : X.Model k) (hX : X.IsHyperbolic) (e : X.E) : X.Model k where
  C := M.C
  θ := M.θ.comp (X.proj e).symm.toAlgHom.toRingHom
  θ_algebraMap x := by simpa using M.θ_algebraMap x
  f := (MulAut.conj e).toMonoidHom.comp M.f
  continuous := (continuous_const.mul M.continuous).mul continuous_const
  proj_apply s y := by simp [M.proj_apply]
  ker := by rw [MonoidHom.ker_comp_of_injective _ _ (MulAut.conj e).injective, M.ker]
  map := by
    rw [← Subgroup.map_map, M.map]
    exact Subgroup.Normal.conj_smul_eq_self e X.Δ
  cuspGroups := by
    ext I
    have h : (I.map (MulAut.conj e⁻¹).toMonoidHom).map (MulAut.conj e).toMonoidHom = I := by
      ext; simp [mul_assoc]
    have hI : I ∈ X.cuspGroups ↔ I.map (MulAut.conj e⁻¹).toMonoidHom ∈ X.cuspGroups :=
      ⟨fun hI => hX.conj_mem_cuspGroups hI _, fun hI => h ▸ hX.conj_mem_cuspGroups hI e⟩
    rw [hI, M.cuspGroups]
    refine exists_congr fun V => and_congr_right fun _ => and_congr_right fun _ => ?_
    conv_rhs => rw [← h, Subgroup.coe_map, MonoidHom.coe_comp, Set.image_comp]
    exact (Set.image_eq_image (MulAut.conj e).injective).symm

theorem Model.exists_of_embedding (M : X.Model k) (hX : X.IsHyperbolic)
    (θ : AlgebraicClosure K →+* M.C.Ω)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)) :
    ∃ e : X.E, (M.conj hX e).θ = θ := by
  let _ : Algebra K M.C.Ω := ((algebraMap k M.C.Ω).comp (algebraMap K k)).toAlgebra
  let _ : Algebra (AlgebraicClosure K) M.C.Ω := M.θ.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) M.C.Ω :=
    .of_algebraMap_eq fun x => (M.θ_algebraMap x).symm
  let φ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨θ, hθ⟩
  obtain ⟨e, he⟩ := X.surjective (φ.restrictNormal' (AlgebraicClosure K)).symm
  refine ⟨e, RingHom.ext fun x => ?_⟩
  change M.θ ((X.proj e).symm x) = θ x
  rw [he]
  exact φ.restrictNormal_commutes (AlgebraicClosure K) x

end conj

section covers
variable {K k : Type} [Field K] [NumberField K] [Field k] [Algebra K k] {X : Extension K}

theorem Level.nonempty_model_of_linear (Y : X.Level) [Algebra Y.L k] (M : X.Model k)
    (hθ : ∀ x : Y.L, M.θ (Y.τ (algebraMap _ _ x)) = algebraMap k _ (algebraMap Y.L k x)) :
    Nonempty (Y.toExtension.Model k) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let H := Y.R.comap M.f M.continuous
  have hH : ∀ s, ∃ g ∈ M.C.geometric, s * g ∈ H := fun s => by
    obtain ⟨r, hr, h⟩ := (Y.mem_map_proj (X.proj (M.f s))).2 fun x => M.θ.injective (by
      rw [M.proj_apply, hθ]
      exact (s.restrictScalars k).commutes _)
    obtain ⟨g, hg, h'⟩ := M.map.ge (show (M.f s)⁻¹ * r ∈ X.Δ by simp [h])
    exact ⟨g, hg, show M.f (s * g) ∈ Y.R by rwa [map_mul, h', mul_inv_cancel_left]⟩
  have hker : M.C.kernel ≤ H.toSubgroup := fun s hs =>
    show M.f s ∈ Y.R by rw [MonoidHom.mem_ker.1 (M.ker.ge hs).1]; exact one_mem _
  let j := galoisInclusion M.C H
  let f : (M.C.Ω ≃ₐ[coverField M.C H] M.C.Ω) →* Y.R :=
    (M.f.comp j).codRestrict Y.R (galoisInclusion_mem M.C H)
  have himage : ∀ S, f '' (j ⁻¹' S) = Subtype.val ⁻¹' (M.f '' S) := fun S => by
    refine subset_antisymm (Set.image_subset_iff.2 fun s hs => ⟨j s, hs, rfl⟩) ?_
    rintro ⟨_, hr⟩ ⟨s, hs, rfl⟩
    obtain ⟨t, rfl⟩ := exists_galoisInclusion_eq M.C H (s := s) hr
    exact ⟨t, hs, rfl⟩
  refine ⟨{
    C := cover M.C H hH
    θ := M.θ.comp Y.τ.toAlgHom.toRingHom
    θ_algebraMap := hθ
    f := f
    continuous := (M.continuous.comp (continuous_galoisInclusion M.C H)).subtype_mk _
    proj_apply := fun s y => (congrArg M.θ (Y.proj_apply (f s) y)).trans (M.proj_apply (j s) _)
    ker := Subgroup.ext fun s => ?_
    map := Subgroup.ext fun r => (Set.ext_iff.1 (himage M.C.geometric) r).trans
      ((SetLike.ext_iff.1 M.map r.1).trans (Y.mem_ker_proj r).symm)
    cuspGroups := Set.ext fun I => ⟨?_, ?_⟩ }⟩
  · rw [mem_kernel_cover M.C H hH hker, ← M.ker]
    exact and_congr Subtype.ext_iff Iff.rfl
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨V, hV, hc, h⟩ := M.cuspGroups.le hJ
    exact ⟨V, hV, (comap_mem_coverCusps M.C H V).2 hc,
      (congrArg (Set.preimage Subtype.val) h).trans (himage (M.C.inertia V)).symm⟩
  · rintro ⟨V, hV, hc, h⟩
    exact ⟨(M.C.inertiaGroup V).map M.f,
      M.cuspGroups.ge ⟨V, hV, (comap_mem_coverCusps M.C H V).1 hc, rfl⟩,
      SetLike.coe_injective (h.trans (himage (M.C.inertia V))).symm⟩

theorem Level.nonempty_model (Y : X.Level) (hX : X.IsHyperbolic) [Algebra Y.L k]
    [IsScalarTower K Y.L k] (M : X.Model k) : Nonempty (Y.toExtension.Model k) := by
  let _ : Algebra Y.L M.C.Ω := ((algebraMap k M.C.Ω).comp (algebraMap Y.L k)).toAlgebra
  let φ : AlgebraicClosure Y.L →ₐ[Y.L] M.C.Ω := IsAlgClosed.lift
  obtain ⟨e, he⟩ := M.exists_of_embedding hX (φ.toRingHom.comp Y.τ.symm.toAlgHom.toRingHom)
    fun x => by
      change φ (Y.τ.symm _) = _
      rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K Y.L k]
      exact φ.commutes (algebraMap K Y.L x)
  refine Y.nonempty_model_of_linear (M.conj hX e) fun x => ?_
  rw [he]
  exact (congrArg φ (Y.τ.symm_apply_apply _)).trans (φ.commutes x)

end covers

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
