import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartPrincipalSeriesMap
open CategoryTheory Limits CochainComplex _root_.ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G] {κ : Type} (Z : Kos κ (Rep.{0} R G)) (hz : ∀ i ≠ 0, IsZero (Z.C.X i))
include hz

theorem koszul_exists_quasiIsogeny_of_annihilates [Fintype κ] {W : Rep.{0} R G} (π : Z.C.X 0 ⟶ W) (hπ : ∀ a, (Z.U a).f 0 ≫ π = 0) (u : R)
    (kill : ∀ l : List κ, l.Nodup → (∀ a, a ∈ l) → ∀ i : ℤ, i + 1 < 0 → Kill u ((Kos.cones l).obj Z).C i)
    (inj : ∀ y, π.hom y = 0 → u • y ∈ J Z Finset.univ) (surj : ∀ w, ∃ y, u • w = π.hom y) :
    ∃ f : kos.obj Z ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar u f := by
  set L := (Finset.univ : Finset κ).toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hLf : L.toFinset = Finset.univ := by simp [L]
  set K := (Kos.cones L).obj Z
  change ∃ f : K.C ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar u f
  have πJ : ∀ y ∈ J Z Finset.univ, π.hom y = 0 := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => π.hom y = 0) ?_ (map_zero _) (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero])
      (fun c _ _ a => by rw [map_smul, a, smul_zero]) hy
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨b, _, w, rfl⟩ := hx
    have := ap_eq (hπ b) w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, zero_ap] using this
  have hd : ∀ i, (ComplexShape.up ℤ).Rel i 0 → K.C.d i 0 ≫ (r Z L ≫ π) = 0 := by
    intro i hi
    obtain rfl : i = -1 := by simp only [ComplexShape.up_Rel] at hi; omega
    ext x
    simp only [Rep.hom_comp]
    refine (πJ _ ?_).trans rfl
    rw [← hLf]
    exact (range_iff Z hz L _).1 ⟨x, rfl⟩
  let f : K.C ⟶ one.obj W := HomologicalComplex.mkHomToSingle (r Z L ≫ π) hd
  have hf0 : f.f 0 = (r Z L ≫ π) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W).inv :=
    HomologicalComplex.mkHomToSingle_f _ _
  have zW : ∀ i, i ≠ 0 → ∀ y : (one.obj W).X i, y = 0 := fun i hi y =>
    eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 W i hi) y
  set e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 W
  have ehi : ∀ y, e.inv.hom (e.hom.hom y) = y := fun y => by
    have := ap_eq e.hom_inv_id y
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  have eih : ∀ w, e.hom.hom (e.inv.hom w) = w := fun w => by
    have := ap_eq e.inv_hom_id w
    simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] using this
  refine ⟨f, ?_⟩
  intro i x y hx hy
  rcases lt_trichotomy (i + 1) 0 with h | h | h
  · obtain ⟨a, ea⟩ := kill L hL (fun a => by simp [L]) i h x hx
    exact ⟨a, 0, ea, (zW i (by omega) _).trans (zW i (by omega) _).symm⟩
  · obtain rfl : i = -1 := by omega
    rw [zW (-1) (by omega) y, map_zero] at hy
    have hy' : ((r Z L ≫ π) ≫ e.inv).hom x = 0 := by rw [← hf0]; exact hy
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hy'
    have hπx : π.hom ((r Z L).hom x) = 0 := by
      have := congrArg e.hom.hom hy'
      rwa [eih, map_zero] at this
    have hux := inj _ hπx
    rw [← map_smul, ← hLf] at hux
    obtain ⟨z, ez⟩ := (range_iff Z hz L (u • x)).2 hux
    exact ⟨z, 0, ez, (zW (-1) (by omega) _).trans (zW (-1) (by omega) _).symm⟩
  · by_cases h0 : i = 0
    · subst h0
      obtain ⟨y₀, ey₀⟩ := surj (e.hom.hom y)
      have hK1 := pos_zero Z hz L 1 one_pos
      refine ⟨((Z.incl L).f 0).hom y₀, 0, ?_, ?_⟩
      · exact (eq_zero_of_isZero hK1 _).trans (eq_zero_of_isZero hK1 _).symm
      · rw [map_zero, add_zero, hf0]
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
        have ri := ap_eq (r_incl Z L) y₀
        simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, id_ap] at ri
        rw [ri, ← ey₀, map_smul, ehi]
    · have hK := pos_zero Z hz L (i + 1) h
      refine ⟨0, 0, (eq_zero_of_isZero hK _).trans (eq_zero_of_isZero hK _).symm, ?_⟩
      exact (zW i h0 _).trans (zW i h0 _).symm

omit hz

theorem koszul_of_module_exists_quasiIsogeny_of_annihilates [Fintype κ] {V W : Rep.{0} R G} (U : κ → (V ⟶ V)) (comm : ∀ a b, U a ≫ U b = U b ≫ U a) (π : V ⟶ W)
    (hπ : ∀ a, U a ≫ π = 0) (u : R)
    (kill : ∀ l : List κ, l.Nodup → (∀ a, a ∈ l) → ∀ i : ℤ, i + 1 < 0 →
      Kill u ((Kos.cones l).obj (Kos.of (one.obj V) fun a => one.map (U a))).C i)
    (inj : ∀ y, π.hom y = 0 → u • y ∈ S U Finset.univ) (surj : ∀ w, ∃ y, u • w = π.hom y) :
    ∃ f : kos.obj (Kos.of (one.obj V) fun a => one.map (U a)) ⟶ one.obj W, IsIsogenyQuasiIsoUpToScalar u f := by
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
  have hJ : ∀ s y, y ∈ J Z s ↔ e.hom.hom y ∈ S U s := by
    intro s y
    have hm : Submodule.map (e.hom.hom : Z.C.X 0 →ₗ[R] V) (J Z s) = S U s := by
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
  exact koszul_exists_quasiIsogeny_of_annihilates Z hz (e.hom ≫ π) (fun a => ext_ap fun y => by
      have := ap_eq (hπ a) (e.hom.hom y)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, zero_ap] at this ⊢
      rw [hU0, eih]; exact this) u kill
    (fun y h => by
      rw [hJ, map_smul]
      exact inj _ (by simpa only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] using h))
    (fun w => by
      obtain ⟨y, hy⟩ := surj w
      exact ⟨e.inv.hom y, by simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, eih]; exact hy⟩)

end ArtinAllFieldsProofs.ChartPrincipalSeriesMap
