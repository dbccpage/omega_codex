import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Covers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Covers
open Layers.Covers Layers.Constants

variable {K : Type} [Field K] [NumberField K] {X : Extension K}

abbrev constantExtension (M : X.Model K) (L : Type) [Field L] [Algebra K L] [Algebra L M.C.Ω]
    [IsScalarTower K L M.C.Ω] [Algebra.IsAlgebraic K L] : X.Model L where
  C := Layers.Constants.baseChange M.C L
  θ := M.θ
  θ_algebraMap x := (M.θ_algebraMap x).trans (IsScalarTower.algebraMap_apply K L M.C.Ω x)
  f := M.f.comp (restrict M.C L)
  continuous := M.continuous.comp (continuous_restrict M.C L)
  proj_apply _ := M.proj_apply _
  ker := by
    rw [geometric_baseChange, ← MonoidHom.comap_ker, ← Subgroup.comap_inf, M.ker,
      ← map_kernel M.C L, Subgroup.comap_map_eq_self_of_injective (restrict_injective M.C L)]
  map := by
    rw [geometric_baseChange, ← Subgroup.map_map,
      Subgroup.map_comap_eq_self (geometric_le_range M.C L), M.map]
  cuspGroups := by
    rw [M.cuspGroups, places_baseChange]
    refine Set.ext fun I => exists_congr fun V => and_congr_right fun hV =>
      and_congr (mem_cusps_baseChange M.C L hV).symm ?_
    rw [MonoidHom.coe_comp, Set.image_comp, image_inertia M.C L hV]

omit [NumberField K] in
theorem exists_model_cover {k : Type} [Field k] [CharZero k] [Algebra K k] (Y : X.Level)
    [Algebra Y.L k] (M : X.Model k)
    (hθ : ∀ x : Y.L, M.θ (Y.τ (algebraMap _ _ x)) = algebraMap k _ (algebraMap Y.L k x)) :
    ∃ (hH : _) (N : Y.toExtension.Model k), N.C = cover M.C (Y.R.comap M.f M.continuous) hH := by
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
  refine ⟨hH, {
    C := cover M.C H hH
    θ := M.θ.comp Y.τ.toAlgHom.toRingHom
    θ_algebraMap := hθ
    f := f
    continuous := (M.continuous.comp (continuous_galoisInclusion M.C H)).subtype_mk _
    proj_apply := fun s y => (congrArg M.θ (Y.proj_apply (f s) y)).trans (M.proj_apply (j s) _)
    ker := Subgroup.ext fun s => ?_
    map := Subgroup.ext fun r => (Set.ext_iff.1 (himage M.C.geometric) r).trans
      ((SetLike.ext_iff.1 M.map r.1).trans (Y.mem_ker_proj r).symm)
    cuspGroups := Set.ext fun I => ⟨?_, ?_⟩ }, rfl⟩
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

structure IsLevelField (M : X.Model K) (Y : X.Level) (D : FieldCurve Y.L) [Algebra M.C.F D.F]
    (i : D.F →ₐ[M.C.F] M.C.Ω) : Prop where
  constants : ∀ c, i (algebraMap Y.L D.F c) = M.θ (Y.τ (algebraMap _ _ c))
  fixes : ∀ s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω, (∀ x, s (i x) = i x) ↔ M.f s ∈ Y.R
  cusps : ∀ V ∈ M.C.places,
    V.comap (i : D.F →+* M.C.Ω) ∈ D.cusps ↔ V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps

theorem exists_isLevelField (M : X.Model K) (Y : X.Level) :
    ∃ (N : Y.toExtension.Model Y.L) (_ : Algebra M.C.F N.C.F) (i : _), IsLevelField M Y N.C i := by
  let _ : Algebra Y.L M.C.Ω := (M.θ.comp (Y.τ.toRingHom.comp (algebraMap Y.L _))).toAlgebra
  have : IsScalarTower K Y.L M.C.Ω := .of_algebraMap_eq fun x =>
    ((congrArg M.θ (Y.τ.commutes x)).trans (M.θ_algebraMap x)).symm
  let B := constantExtension M Y.L
  obtain ⟨hH, N, hN⟩ := exists_model_cover Y B fun _ => rfl
  refine ⟨N, ?_⟩
  rw [hN]
  let H := Y.R.comap B.f B.continuous
  let _ : Algebra M.C.F (coverField B.C H) := ((IntermediateField.inclusion
    (le_coverField B.C H)).toRingHom.comp (toCompositum M.C Y.L)).toAlgebra
  refine ⟨‹_›, ⟨(coverField B.C H).val.toRingHom, fun _ => rfl⟩, fun _ => rfl,
    fun s => ⟨fun h => ?_, fun h x => ?_⟩, fun V hV =>
      (comap_mem_coverCusps B.C H V).trans (mem_cusps_baseChange M.C Y.L hV)⟩
  · exact galoisInclusion_mem B.C H { s.toRingEquiv with commutes' := h }
  · have hs (c) : s (algebraMap Y.L M.C.Ω c) = algebraMap Y.L M.C.Ω c :=
      (M.proj_apply s _).symm.trans (congrArg M.θ ((Y.mem_map_proj _).1 ⟨_, h, rfl⟩ c))
    exact (mem_coverField B.C H x).1 x.2
      { s.toRingEquiv with commutes' := fun y => apply_eq_of_mem_compositum M.C Y.L s hs y.2 } h

namespace IsLevelField
variable {M : X.Model K} {Y : X.Level} {D : FieldCurve Y.L} [Algebra M.C.F D.F]
  {i : D.F →ₐ[M.C.F] M.C.Ω} (h : IsLevelField M Y D i)
include h

theorem finiteDimensional : FiniteDimensional M.C.F D.F := by
  have : FiniteDimensional M.C.F i.fieldRange := by
    rw [← InfiniteGalois.isOpen_iff_finite]
    refine Subgroup.isOpen_mono (H₁ := (Y.R.comap M.f M.continuous).toSubgroup) ?_
      (OpenSubgroup.isOpen _)
    rintro s hs ⟨_, x, rfl⟩
    exact (h.fixes s).2 hs x
  let e : D.F ≃ₐ[M.C.F] i.fieldRange := AlgEquiv.ofInjectiveField i
  exact e.symm.toLinearEquiv.finiteDimensional

omit [NumberField K] in
theorem algebraMap_eq (c : K) :
    algebraMap Y.L D.F (algebraMap K Y.L c) = algebraMap M.C.F D.F (algebraMap K M.C.F c) :=
  i.injective <| (h.constants _).trans <| (congrArg M.θ (Y.τ.commutes c)).trans <|
    (M.θ_algebraMap c).trans (i.commutes (algebraMap K M.C.F c)).symm

theorem place {v : ValuationSubring D.F} (hv : v ≠ ⊤) (hL : ∀ c, algebraMap Y.L D.F c ∈ v) :
    v.comap (algebraMap M.C.F D.F) ≠ ⊤ ∧
      (∀ c, algebraMap K M.C.F c ∈ v.comap (algebraMap M.C.F D.F)) ∧
      (v ∈ D.cusps ↔ v.comap (algebraMap M.C.F D.F) ∈ M.C.cusps) := by
  have := h.finiteDimensional
  have hK (c) : algebraMap K M.C.F c ∈ v.comap (algebraMap M.C.F D.F) := by
    rw [ValuationSubring.mem_comap, ← h.algebraMap_eq]
    exact hL _
  refine ⟨fun e => hv <| top_unique fun x _ => Layers.Places.mem_of_isAlgebraic (F := M.C.F) (V := v)
    (fun c => e.ge (ValuationSubring.mem_top c)) (Algebra.IsAlgebraic.isAlgebraic x), hK, ?_⟩
  obtain ⟨V, rfl⟩ := Layers.Places.exists_comap_eq (i : D.F →+* M.C.Ω) v
  rw [ValuationSubring.comap_comap, i.comp_algebraMap] at hK ⊢
  exact h.cusps V ⟨fun e => hv (e ▸ rfl), fun x =>
    Layers.Places.mem_of_isAlgebraic (F := K) (V := V) hK⟩

end IsLevelField
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Covers
