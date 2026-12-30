import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.KoszulExactness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
open CategoryTheory Limits CochainComplex _root_.ArtinAllFields.EF.Sh ArtinAllFieldsProofs.ChartPrincipalSeriesMap

variable {R G : Type} [CommRing R] [Group G]

@[simp] theorem sum_ap {V W : Rep.{0} R G} {κ : Type} (s : Finset κ) (f : κ → (V ⟶ W)) (x : V) :
    (∑ a ∈ s, f a).hom x = ∑ a ∈ s, (f a).hom x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s h e => simp [Finset.sum_insert h, e]

def Nil {C : RepCochainComplex R G} (f : C ⟶ C) (i : ℤ) : Prop :=
  ∀ x : C.X (i + 1), (C.d (i + 1) (i + 1 + 1)).hom x = 0 → ∃ a : C.X i, (f.f (i + 1)).hom x = (C.d i (i + 1)).hom a

variable {κ : Type}

theorem nil_cone {D : RepCochainComplex R G} (φ : D ⟶ D) (h : φ ≫ φ = φ ≫ φ) (i : ℤ) : Nil (mappingCone.map φ φ φ φ h) i := by
  intro x hx
  set a := ((mappingCone.fst φ).1.v (i + 1) (i + 1 + 1) rfl).hom x with ha
  set b := ((mappingCone.snd φ).v (i + 1) (i + 1) (add_zero _)).hom x with hb
  have e2 := cone_snd_d φ (i + 1) x
  rw [hx, map_zero, ← ha, ← hb] at e2
  refine ⟨((mappingCone.inl φ).v (i + 1) i (by omega)).hom b, ?_⟩
  rw [cone_d_inl, cone_split φ (i + 1) (((mappingCone.map φ φ φ φ h).f (i + 1)).hom x)]
  have f1 := ap_eq (PatchedBaseChange.map_fst h (i + 1) (i + 1 + 1) rfl) x
  have f2 := ap_eq (PatchedBaseChange.map_snd h (i + 1)) x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at f1 f2
  rw [f1, f2, ← ha, ← hb, eq_neg_of_add_eq_zero_left e2.symm, map_neg, neg_add_eq_sub]

theorem nil_head (A : Kos κ (Rep.{0} R G)) (k : κ) (i : ℤ) : Nil (((Kos.cone k).obj A).U k) i :=
  nil_cone (A.U k) (A.comm k k) i

theorem Nil.of_iso {A B : Kos κ (Rep.{0} R G)} (e : A ≅ B) (a : κ) {i : ℤ} (h : Nil (B.U a) i) : Nil (A.U a) i := by
  intro x hx
  have c := fun j y => ap_eq (congrArg (fun φ : A.C ⟶ B.C => φ.f j) (e.hom.2 a)) y
  simp only [HomologicalComplex.comp_f, Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at c
  have hd := ap_eq (e.hom.1.comm (i + 1) (i + 1 + 1)) x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  rw [hx, map_zero] at hd
  obtain ⟨y, hy⟩ := h _ hd
  refine ⟨(e.inv.1.f i).hom y, ?_⟩
  have hi : ∀ j z, (e.inv.1.f j).hom ((e.hom.1.f j).hom z) = z := fun j z => by
    have h : e.hom.1 ≫ e.inv.1 = 𝟙 A.C := congrArg Subtype.val e.hom_inv_id
    exact ap_eq (congrArg (fun φ : A.C ⟶ A.C => φ.f j) h) z
  have hd' := ap_eq (e.inv.1.comm i (i + 1)) y
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd'
  rw [hd', ← hy, ← c, hi]

theorem nil_mem (Z : Kos κ (Rep.{0} R G)) {l : List κ} {a : κ} (h : a ∈ l) (i : ℤ) : Nil (((Kos.cones l).obj Z).U a) i := by
  obtain ⟨P⟩ := PatchedBaseChange.cones_perm (𝒞 := Rep.{0} R G) (List.perm_cons_erase h)
  exact Nil.of_iso (P.app Z) a (nil_head _ a i)

theorem Kill.of_iso {u : R} {A B : Kos κ (Rep.{0} R G)} (e : A ≅ B) {i : ℤ} (h : Kill u B.C i) : Kill u A.C i := by
  intro x hx
  have hd := ap_eq (e.hom.1.comm (i + 1) (i + 1 + 1)) x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  rw [hx, map_zero] at hd
  obtain ⟨y, hy⟩ := h _ hd
  refine ⟨(e.inv.1.f i).hom y, ?_⟩
  have hh : e.hom.1 ≫ e.inv.1 = 𝟙 A.C := congrArg Subtype.val e.hom_inv_id
  have hi : (e.inv.1.f (i + 1)).hom ((e.hom.1.f (i + 1)).hom x) = x := ap_eq (congrArg (fun φ : A.C ⟶ A.C => φ.f (i + 1)) hh) x
  have hd' := ap_eq (e.inv.1.comm i (i + 1)) y
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd'
  rw [hd', ← hy, map_smul]
  congr 1
  exact hi.symm

theorem map_add' (Z Z' : Kos κ (Rep.{0} R G)) : ∀ (l : List κ) (t u w : Z ⟶ Z'), w.1 = t.1 + u.1 →
    ((Kos.cones l).map w).1 = ((Kos.cones l).map t).1 + ((Kos.cones l).map u).1
  | [], _, _, _, h => h
  | k :: l, t, u, w, h => by
    have e := map_add' Z Z' l t u w h
    ext i : 1
    have f0 := fun (v : Z ⟶ Z') => ((Kos.cones l).map v).2 k
    change (mappingCone.map _ _ ((Kos.cones l).map w).1 ((Kos.cones l).map w).1 (f0 w)).f i =
      (mappingCone.map _ _ ((Kos.cones l).map t).1 ((Kos.cones l).map t).1 (f0 t)).f i +
        (mappingCone.map _ _ ((Kos.cones l).map u).1 ((Kos.cones l).map u).1 (f0 u)).f i
    refine (PatchedBaseChange.ext_to' _ _).2 ⟨?_, ?_⟩
    · rw [Preadditive.add_comp, PatchedBaseChange.map_fst, PatchedBaseChange.map_fst, PatchedBaseChange.map_fst, e]; simp
    · rw [Preadditive.add_comp, PatchedBaseChange.map_snd, PatchedBaseChange.map_snd, PatchedBaseChange.map_snd, e]; simp

theorem map_smul_id (Z : Kos κ (Rep.{0} R G)) (c : R) : ∀ (l : List κ) (w : Z ⟶ Z), w.1 = c • 𝟙 _ →
    ((Kos.cones l).map w).1 = c • 𝟙 _
  | [], _, h => h
  | k :: l, w, h => by
    have e := map_smul_id Z c l w h
    ext i : 1
    change (mappingCone.map _ _ ((Kos.cones l).map w).1 ((Kos.cones l).map w).1 (((Kos.cones l).map w).2 k)).f i =
      c • 𝟙 ((mappingCone (((Kos.cones l).obj Z).U k)).X i)
    refine (PatchedBaseChange.ext_to' _ _).2 ⟨?_, ?_⟩
    · rw [PatchedBaseChange.map_fst, e]; simp
    · rw [PatchedBaseChange.map_snd, e]; simp

variable (Z : Kos κ (Rep.{0} R G))

def Null (l : List κ) (t : Z ⟶ Z) (i : ℤ) : Prop := Nil ((Kos.cones l).map t).1 i

variable {Z}

theorem null_sum (l : List κ) (i : ℤ) (T : κ → (Z ⟶ Z)) : ∀ (m : List κ), (∀ a ∈ m, a ∈ l) →
    ∀ w : Z ⟶ Z, w.1 = (m.map fun a => (T a).1 ≫ Z.U a).sum → Null Z l w i
  | [], _, w, e => by
    intro x _
    have h0 : w.1 = (0 : R) • 𝟙 _ := by simp [e]
    refine ⟨0, ?_⟩
    rw [map_smul_id Z 0 l w h0]
    simp
  | a :: m, hm, w, e => by
    intro x hx
    let t : Z ⟶ Z := T a ≫ PatchedBaseChange.opU Z a
    let w' : Z ⟶ Z := ⟨(m.map fun a => (T a).1 ≫ Z.U a).sum, fun j => by
      have := w.2 j
      rw [e, List.map_cons, List.sum_cons, Preadditive.comp_add, Preadditive.add_comp] at this
      exact add_left_cancel (this.trans (congrArg (· + _) (t.2 j).symm))⟩
    obtain ⟨y', hy'⟩ := null_sum l i T m (fun b hb => hm b (List.mem_cons_of_mem _ hb)) w' rfl x hx
    have ha : Null Z l t i := by
      intro x hx
      rw [Functor.map_comp, PatchedBaseChange.cones_opU]
      change ∃ y, ((((Kos.cones l).map (T a)).1 ≫ ((Kos.cones l).obj Z).U a).f (i + 1)).hom x = _
      set ψ := ((Kos.cones l).map (T a)).1
      have hd := ap_eq (ψ.comm (i + 1) (i + 1 + 1)) x
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
      rw [hx, map_zero] at hd
      obtain ⟨y, hy⟩ := nil_mem Z (hm a List.mem_cons_self) i _ hd
      exact ⟨y, by simpa using hy⟩
    obtain ⟨y, hy⟩ := ha x hx
    refine ⟨y + y', ?_⟩
    rw [map_add' Z Z l t w' w (by rw [e, List.map_cons, List.sum_cons]; rfl), HomologicalComplex.add_f_apply, add_ap, hy, hy',
      map_add]

theorem kill_of_factor [Fintype κ] {Z' : Kos κ (Rep.{0} R G)} (n : Z ⟶ Z') (r : Z' ⟶ Z) (d : R) (T : κ → (Z ⟶ Z)) {l : List κ}
    (hl : ∀ a, a ∈ l) (e : (n ≫ r).1 = d • 𝟙 _ + ∑ a, (T a).1 ≫ Z.U a) {i : ℤ}
    (ex : Kill 1 ((Kos.cones l).obj Z').C i) : Kill d ((Kos.cones l).obj Z).C i := by
  intro x hx
  set ν := ((Kos.cones l).map n).1
  set ρ := ((Kos.cones l).map r).1
  let one' : Z ⟶ Z := ⟨d • 𝟙 _, fun j => by simp⟩
  let w : Z ⟶ Z := ⟨∑ a, (T a).1 ≫ Z.U a, fun j => by
    simp only [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun a _ => (T a ≫ PatchedBaseChange.opU Z a).2 j⟩
  obtain ⟨y, hy⟩ := null_sum l i T Finset.univ.toList (fun a _ => hl a) w (Finset.sum_map_toList _ _).symm x hx
  have hd := ap_eq (ν.comm (i + 1) (i + 1 + 1)) x
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hd
  rw [hx, map_zero] at hd
  obtain ⟨z, hz⟩ := ex _ hd
  rw [one_smul] at hz
  have hr := ap_eq (ρ.comm i (i + 1)) z
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hr
  refine ⟨(ρ.f i).hom z - y, ?_⟩
  have key : ((Kos.cones l).map (n ≫ r)).1 = d • 𝟙 _ + ((Kos.cones l).map w).1 := by
    rw [map_add' Z Z l one' w (n ≫ r) e, map_smul_id Z d l one' rfl]
  have k := ap_eq (congrArg (fun φ : ((Kos.cones l).obj Z).C ⟶ ((Kos.cones l).obj Z).C => φ.f (i + 1)) key) x
  rw [Functor.map_comp] at k
  change (ρ.f (i + 1)).hom ((ν.f (i + 1)).hom x) = _ at k
  rw [HomologicalComplex.add_f_apply, add_ap, hy, HomologicalComplex.smul_f_apply, smul_ap, HomologicalComplex.id_f, id_ap] at k
  rw [map_sub, hr, ← hz, k]
  simp

end ArtinAllFieldsProofs.KoszulCohomologyAnnihilator
