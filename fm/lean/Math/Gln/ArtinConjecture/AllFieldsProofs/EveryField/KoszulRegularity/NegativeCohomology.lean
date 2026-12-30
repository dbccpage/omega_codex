import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open CategoryTheory Limits CochainComplex _root_.ArtinAllFields.EF.Sh ArtinAllFieldsProofs.ChartPrincipalSeriesMap

variable {R G κ : Type} [CommRing R] [Group G]

theorem kill_ordered (Z : Kos κ (Rep.{0} R G)) (hz : ∀ i ≠ 0, IsZero (Z.C.X i)) : ∀ (l : List κ),
    (∀ pre k post, l = post ++ k :: pre → ∀ y : Z.C.X 0, ((Z.U k).f 0).hom y ∈ J Z pre.toFinset → y ∈ J Z pre.toFinset) →
    ∀ i : ℤ, i + 1 < 0 → Kill 1 ((Kos.cones l).obj Z).C i
  | [], _, i, hi => Kill.of_isZero (hz _ (by omega))
  | k :: l, reg, i, hi => by
    have IH := kill_ordered Z hz l fun pre k' post e => reg pre k' (k :: post) (by rw [e]; rfl)
    set K := (Kos.cones l).obj Z
    rw [← mul_one (1 : R)]
    refine cone_kill (K.U k) ?_ (IH i hi)
    intro a ha hb
    by_cases h : i + 1 + 1 < 0
    · exact IH (i + 1) h a ha
    · obtain rfl : i = -2 := by omega
      obtain ⟨b, eb⟩ := hb
      have h1 : (r Z l).hom (((K.U k).f 0).hom a) ∈ J Z l.toFinset := (range_iff Z hz l _).1 ⟨b, eb⟩
      have eU := ap_eq (r_U Z l k) a
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at eU
      rw [eU] at h1
      obtain ⟨z, ez⟩ := (range_iff Z hz l a).2 (reg l k [] rfl _ h1)
      exact ⟨z, by rw [one_smul, ez]; rfl⟩

theorem kill_ordered_one {V : Rep.{0} R G} (U : κ → (V ⟶ V)) (comm : ∀ a b, U a ≫ U b = U b ≫ U a) (l : List κ)
    (reg : ∀ pre k post, l = post ++ k :: pre → ∀ y : V,
      (U k).hom y ∈ Submodule.span R (⋃ b ∈ pre.toFinset, Set.range (U b).hom) →
        y ∈ Submodule.span R (⋃ b ∈ pre.toFinset, Set.range (U b).hom)) (i : ℤ) (hi : i + 1 < 0) :
    Kill 1 ((Kos.cones l).obj (Kos.of (one.obj V) fun a => one.map (U a))).C i := by
  set Z := Kos.of (one.obj V) fun a => one.map (U a)
  have hZU : Z.U = fun a => one.map (U a) := by
    simp only [Z, Kos.of]
    rw [if_pos fun i j => by rw [← Functor.map_comp, ← Functor.map_comp, comm]]
  have hz : ∀ i ≠ 0, IsZero (Z.C.X i) := fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi
  let e : Z.C.X 0 ≅ V := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V
  have ehi : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    have := ap_eq e.hom_inv_id y
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have eih : ∀ w, e.hom.hom (e.inv.hom w) = w := fun w => by
    have := ap_eq e.inv_hom_id w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have hU0 : ∀ a y, ((Z.U a).f 0).hom y = e.inv.hom ((U a).hom (e.hom.hom y)) := fun a y => by
    rw [hZU]
    exact ap_eq (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 (U a)) y
  have hJ : ∀ (s : Finset κ) y, y ∈ J Z s ↔ e.hom.hom y ∈ Submodule.span R (⋃ b ∈ s, Set.range (U b).hom) := by
    intro s y
    have hm : Submodule.map (e.hom.hom : Z.C.X 0 →ₗ[R] V) (J Z s) = Submodule.span R (⋃ b ∈ s, Set.range (U b).hom) := by
      rw [J, Submodule.map_span]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range, exists_prop]
      constructor
      · rintro ⟨_, ⟨b, hb, y, rfl⟩, rfl⟩
        exact ⟨b, hb, e.hom.hom y, by simp [hU0, eih]⟩
      · rintro ⟨b, hb, v, rfl⟩
        exact ⟨_, ⟨b, hb, e.inv.hom v, rfl⟩, by simp [hU0, eih]⟩
    rw [← hm]
    constructor
    · intro h; exact Submodule.mem_map_of_mem h
    · rintro ⟨y', hy', e'⟩
      have : y' = y := by
        have := congrArg e.inv.hom e'
        simpa [ehi] using this
      exact this ▸ hy'
  refine kill_ordered Z hz l (fun pre k post el y hy => ?_) i hi
  rw [hJ] at hy ⊢
  rw [hU0, eih] at hy
  exact reg pre k post el _ hy

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
