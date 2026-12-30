import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.SurfaceGroup.SurfaceRelation

namespace PadicSections
namespace V

open AbsoluteGrothendieck.CuspedSurfaceGroupWeights in
theorem SurfaceGeneratorsDense.cover {Γ P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {g : ℕ}
    (α β : Fin g → Γ) (hPre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β (Fin.elim0 : Fin 0 → Γ)) (q : Γ →* P)
    (hq : Continuous q) (hs : Function.Surjective q) (U : Subgroup P) [U.Normal]
    (hU : IsOpen (U : Set P)) (y : P) :
    ∃ h ∈ Subgroup.closure (Set.range (SurfaceQuotientGenerators q α β)), h⁻¹ * y ∈ U := by
  have : Finite (P ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  set t1 : Γ →* P ⧸ U := (QuotientGroup.mk' U).comp q with ht1
  set H := (Subgroup.closure (Set.range (SurfaceQuotientGenerators q α β))).map (QuotientGroup.mk' U) with hH
  have hα : ∀ i, t1 (α i) ∈ H := fun i =>
    ⟨q (α i), Subgroup.subset_closure ⟨(i, true), by simp [SurfaceQuotientGenerators]⟩, rfl⟩
  have hβ : ∀ i, t1 (β i) ∈ H := fun i =>
    ⟨q (β i), Subgroup.subset_closure ⟨(i, false), by simp [SurfaceQuotientGenerators]⟩, rfl⟩
  let a : Fin g → H := fun i => ⟨_, hα i⟩
  let b : Fin g → H := fun i => ⟨_, hβ i⟩
  have hrelQ : rel (fun i => t1 (α i)) (fun i => t1 (β i)) (Fin.elim0 : Fin 0 → P ⧸ U) = 1 := by
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → P ⧸ U) (fun c => t1 (Fin.elim0 c)),
      ← SurfaceRelationLocallyConstant.map_rel, hPre.1, map_one]
  have hrel : rel a b (Fin.elim0 : Fin 0 → H) = 1 := by
    apply H.subtype_injective
    rw [SurfaceRelationLocallyConstant.map_rel, map_one]
    rw [Subsingleton.elim (fun c => H.subtype (Fin.elim0 c)) (Fin.elim0 : Fin 0 → P ⧸ U)]
    exact hrelQ
  obtain ⟨t, ⟨htc, htα, htβ, -⟩, -⟩ := hPre.2 H a b Fin.elim0 hrel
  have heq : H.subtype.comp t = t1 := by
    refine ExistsUnique.unique (hPre.2 (P ⧸ U) (fun i => t1 (α i)) (fun i => t1 (β i)) Fin.elim0
      hrelQ) ⟨?_, ?_, ?_, fun c => c.elim0⟩ ⟨SurfaceRelationLocallyConstant.locConst q hq U hU, fun _ => rfl,
        fun _ => rfl, fun c => c.elim0⟩
    · rw [MonoidHom.coe_comp]; exact htc.comp _
    · intro i; simp only [MonoidHom.comp_apply, htα]; rfl
    · intro i; simp only [MonoidHom.comp_apply, htβ]; rfl
  obtain ⟨γ, rfl⟩ := hs y
  have hm : t1 γ ∈ H := by rw [← heq]; exact (t γ).2
  obtain ⟨h, hh, hπ⟩ := hm
  exact ⟨h, hh, QuotientGroup.eq.mp hπ⟩

theorem SurfaceGeneratorsDense.dense {Γ P : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] {g : ℕ}
    (α β : Fin g → Γ) (hPre : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β (Fin.elim0 : Fin 0 → Γ)) (q : Γ →* P)
    (hq : Continuous q) (hs : Function.Surjective q) :
    Dense ((Subgroup.closure (Set.range (SurfaceQuotientGenerators q α β)) : Subgroup P) : Set P) := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨y, hy⟩
  have hV' : IsOpen ((fun z => y * z) ⁻¹' V) := hV.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV'
    (by simpa using hy)
  have : N.toSubgroup.Normal := N.isNormal'
  obtain ⟨h, hh, hu⟩ := SurfaceGeneratorsDense.cover α β hPre q hq hs N.toSubgroup N.isOpen' y
  refine ⟨h, ?_, hh⟩
  have : y * (h⁻¹ * y)⁻¹ ∈ V := hN (inv_mem hu)
  simpa using this

end V
end PadicSections
