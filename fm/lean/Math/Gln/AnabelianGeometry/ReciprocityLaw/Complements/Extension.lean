import Gln.AnabelianGeometry.ReciprocityLaw.Complements.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
open CategoryTheory AlgebraicGeometry Schemes Schemes.Join

variable {K : Type} [Field K] {X : Extension K} {C : SmoothCurve K}

theorem isCurve_iff (X : Extension K) : X.IsCurve ↔ ∃ C, Nonempty (X.Identification C) :=
  ⟨fun ⟨C, _, _, _, _, ξ, f, h, h'⟩ => ⟨⟨C⟩, ⟨ξ, f, h, h'⟩⟩, fun ⟨C, ⟨I⟩⟩ =>
    ⟨C.X, C.smooth, C.separated, C.quasiCompact, C.connected, I.ξ, I.f, I.above, I.cuspGroups⟩⟩

theorem totallySeparatedSpace_pi1 (ξ : SectionsAndComplements.GeomPoint C.X) : TotallySeparatedSpace (SectionsAndComplements.EtaleFundamentalGroup ξ) := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun γ δ h => ?_
  obtain ⟨Y, y, hy⟩ : ∃ Y y, δ.hom.app Y y ≠ γ.hom.app Y y := by
    contrapose! h
    ext Y y
    exact (h Y y).symm
  let : TopologicalSpace ((SectionsAndComplements.fibre ξ).obj Y) := ⊥
  have : DiscreteTopology ((SectionsAndComplements.fibre ξ).obj Y) := ⟨rfl⟩
  have hc : Continuous fun γ : SectionsAndComplements.EtaleFundamentalGroup ξ => (γ.hom.app Y y : (SectionsAndComplements.fibre ξ).obj Y) :=
    continuous_iInf_dom (i := Y) (continuous_iInf_dom (i := y) continuous_induced_dom)
  exact ⟨_, (isClopen_discrete {γ.hom.app Y y}).preimage hc, rfl, hy⟩

theorem conj_mem_cuspidal (I : X.Identification C) (e x : X.E) (hx : x ∈ X.cuspidal) :
    e * x * e⁻¹ ∈ X.cuspidal := by
  obtain ⟨H, hH, hx⟩ := hx
  obtain ⟨S, hS, h⟩ := I.cuspGroups.subset ⟨H, hH, rfl⟩
  obtain ⟨γ, hγ, rfl⟩ := h.superset hx
  obtain ⟨H', hH', h'⟩ := I.cuspGroups.superset ⟨_, conj_mem_cuspidalInertia (I.f.symm e) hS, rfl⟩
  exact ⟨H', hH', h'.superset ⟨_, ⟨γ, hγ, rfl⟩, by simp⟩⟩

variable [CharZero K]

theorem exists_identification (C : SmoothCurve K) (ξ : SectionsAndComplements.GeomPoint C.X) :
    ∃ (X : Extension K) (I : X.Identification C), I.ξ = ξ := by
  obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
  obtain ⟨P⟩ := (comparisonExists K C.X D G C.isSmoothCurve).2 ξ
  obtain ⟨pr, hs, hpr⟩ := exists_projection P
  have := Schemes.Join.isGalois D
  have := totallySeparatedSpace_pi1 ξ
  obtain ⟨f⟩ : Nonempty (SectionsAndComplements.EtaleFundamentalGroup ξ ≃ₜ* _ ⧸ P.φ.ker) := by
    let e := QuotientGroup.quotientKerEquivOfSurjective P.φ P.surjective
    have he : Continuous e := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 P.continuous
    exact ⟨.symm ⟨e, he, he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩⟩
  exact ⟨{
    E := _ ⧸ P.φ.ker
    t2 := f.toHomeomorph.t2Space
    totallyDisconnected := f.toHomeomorph.totallyDisconnectedSpace
    proj := pr.toMonoidHom.comp f.symm.toMonoidHom
    continuous := pr.continuous.comp f.symm.continuous
    surjective := hs.comp f.symm.surjective
    cuspGroups := _ },
    ⟨ξ, f, fun γ => (hpr _ _).2 (congrArg pr (f.symm_apply_apply γ).symm),
      (image_cuspidalInertia P cuspidalInertiaEq C.isSmoothCurve f.toMonoidHom).symm⟩, rfl⟩

theorem exists_model (I : X.Identification C) :
    ∃ M : X.Model K, Nonempty (GenericPoint C.X M.C) := by
  obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C.X C.isSmoothCurve
  obtain ⟨P⟩ := (comparisonExists K C.X D G C.isSmoothCurve).2 I.ξ
  obtain ⟨pr, -, hpr⟩ := exists_projection P
  obtain ⟨hker, hmap⟩ := (bijOn_iff P I.f.toMonoidHom X.Δ).1 <| I.f.toEquiv.bijOn fun γ =>
    ((hpr γ 1).trans ((hpr _ _).1 (I.above γ)).congr_left).symm
  exact ⟨{
    C := D
    θ := P.ι
    θ_algebraMap := P.ι.commutes
    f := I.f.toMonoidHom.comp P.φ
    continuous := I.f.continuous.comp P.continuous
    proj_apply s y := ((P.above_iff s _).1 (I.above _) y).symm
    ker := hker
    map := hmap
    cuspGroups := SetLike.coe_injective.image_injective (I.cuspGroups.trans
      (image_cuspidalInertia P cuspidalInertiaEq C.isSmoothCurve I.f.toMonoidHom)) }, ⟨G⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
