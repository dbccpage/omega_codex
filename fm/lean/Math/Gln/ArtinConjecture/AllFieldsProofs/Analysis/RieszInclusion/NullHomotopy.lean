import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RieszNullHomotopy
open CategoryTheory Limits CochainComplex ArtinAllFields.EF.Sh

section Cone
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]

theorem cone_ext {F G : CochainComplex 𝒞 ℤ} (φ : F ⟶ G) {j : ℤ} {A : 𝒞} {u v : (mappingCone φ).X j ⟶ A}
    (h₁ : (mappingCone.inl φ).v (j + 1) j (by omega) ≫ u = (mappingCone.inl φ).v (j + 1) j (by omega) ≫ v)
    (h₂ : (mappingCone.inr φ).f j ≫ u = (mappingCone.inr φ).f j ≫ v) : u = v := by
  rw [← Category.id_comp u, ← Category.id_comp v, ← mappingCone.id_X φ j (j + 1) rfl]
  simp only [Preadditive.add_comp, Category.assoc, h₁, h₂]

@[reassoc] theorem inl_map {K₁ L₁ K₂ L₂ : CochainComplex 𝒞 ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) (p q : ℤ) (hpq : p + -1 = q) :
    (mappingCone.inl φ₁).v p q hpq ≫ (mappingCone.map φ₁ φ₂ a b comm).f q = a.f p ≫ (mappingCone.inl φ₂).v p q hpq := by
  simp [mappingCone.map]

@[reassoc] theorem inr_map {K₁ L₁ K₂ L₂ : CochainComplex 𝒞 ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) (p : ℤ) :
    (mappingCone.inr φ₁).f p ≫ (mappingCone.map φ₁ φ₂ a b comm).f p = b.f p ≫ (mappingCone.inr φ₂).f p := by
  simp [mappingCone.map]

theorem inr_comp_map {K₁ L₁ K₂ L₂ : CochainComplex 𝒞 ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) : mappingCone.inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b comm = b ≫ mappingCone.inr φ₂ := by
  ext p
  exact inr_map φ₁ φ₂ a b comm p

theorem map_eq_zero {K₁ L₁ K₂ L₂ : CochainComplex 𝒞 ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) (ha : a = 0) (hb : b = 0) : mappingCone.map φ₁ φ₂ a b comm = 0 := by
  subst ha hb
  ext p
  apply cone_ext φ₁
  · rw [inl_map]; simp
  · rw [inr_map]; simp

theorem inr_null {F G : CochainComplex 𝒞 ℤ} (φ : F ⟶ G) : Nonempty (Homotopy (φ ≫ mappingCone.inr φ) 0) :=
  ⟨HomologicalComplex.homotopyCofiber.inrCompHomotopy φ (fun j => ⟨j - 1, by simp⟩)⟩

theorem cone_htpy {F F' : CochainComplex 𝒞 ℤ} (φ : F ⟶ F) (φ' : F' ⟶ F') (u v : F ⟶ F')
    (hu : φ ≫ u = u ≫ φ') (hv : φ ≫ v = v ≫ φ') (h : ∀ i j, F.X i ⟶ F'.X j)
    (e : ∀ i j k, i + 1 = j → j + 1 = k → u.f j = F.d j k ≫ h k j + h j i ≫ F'.d i j + v.f j)
    (c : ∀ i j, φ.f i ≫ h i j = h i j ≫ φ'.f j) :
    ∃ h' : ∀ i j, (mappingCone φ).X i ⟶ (mappingCone φ').X j,
      (∀ i j k, i + 1 = j → j + 1 = k → (mappingCone.map φ φ' u u hu).f j =
        (mappingCone φ).d j k ≫ h' k j + h' j i ≫ (mappingCone φ').d i j + (mappingCone.map φ φ' v v hv).f j) ∧
      ∀ (ψ : F ⟶ F) (ψ' : F' ⟶ F') (hψ : φ ≫ ψ = ψ ≫ φ) (hψ' : φ' ≫ ψ' = ψ' ≫ φ'),
        (∀ i j, ψ.f i ≫ h i j = h i j ≫ ψ'.f j) →
        ∀ i j, (mappingCone.map φ φ ψ ψ hψ).f i ≫ h' i j = h' i j ≫ (mappingCone.map φ' φ' ψ' ψ' hψ').f j := by
  let H : ∀ i j, (mappingCone φ).X i ⟶ (mappingCone φ').X j := fun i j =>
    if hij : j + 1 = i then
      -((mappingCone.fst φ).1.v i (i + 1) rfl ≫ h (i + 1) i ≫ (mappingCone.inl φ').v i j (by omega)) +
        (mappingCone.snd φ).v i i (add_zero i) ≫ h i j ≫ (mappingCone.inr φ').f j
    else 0
  have inlH (j : ℤ) : (mappingCone.inl φ).v (j + 1 + 1) (j + 1) (by omega) ≫ H (j + 1) j =
      -(h (j + 1 + 1) (j + 1) ≫ (mappingCone.inl φ').v (j + 1) j (by omega)) := by
    simp [H]
  have inrH (j : ℤ) : (mappingCone.inr φ).f (j + 1) ≫ H (j + 1) j = h (j + 1) j ≫ (mappingCone.inr φ').f j := by
    simp [H]
  have inlH' (j : ℤ) {W : 𝒞} (g : (mappingCone φ').X j ⟶ W) : (mappingCone.inl φ).v (j + 1 + 1) (j + 1) (by omega) ≫ H (j + 1) j ≫ g =
      -(h (j + 1 + 1) (j + 1) ≫ (mappingCone.inl φ').v (j + 1) j (by omega) ≫ g) := by
    rw [← Category.assoc, inlH, Preadditive.neg_comp, Category.assoc]
  have inrH' (j : ℤ) {W : 𝒞} (g : (mappingCone φ').X j ⟶ W) : (mappingCone.inr φ).f (j + 1) ≫ H (j + 1) j ≫ g = h (j + 1) j ≫ (mappingCone.inr φ').f j ≫ g := by
    rw [← Category.assoc, inrH, Category.assoc]
  refine ⟨H, ?_, ?_⟩
  · rintro i _ _ rfl rfl
    apply cone_ext φ
    · rw [inl_map, e (i + 1) (i + 1 + 1) (i + 1 + 1 + 1) rfl rfl, Preadditive.comp_add, Preadditive.comp_add, inl_map,
        ← Category.assoc ((mappingCone.inl φ).v _ _ _) ((mappingCone φ).d _ _) _,
        mappingCone.inl_v_d φ (i + 1 + 1) (i + 1) (i + 1 + 1 + 1) (by omega) (by omega),
        ← Category.assoc ((mappingCone.inl φ).v _ _ _) (H _ _) _, inlH i]
      simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, inrH, inlH,
        mappingCone.inl_v_d φ' (i + 1) i (i + 1 + 1) (by omega) (by omega), Preadditive.comp_sub, Preadditive.comp_neg,
        reassoc_of% (c (i + 1 + 1) (i + 1))]
      abel
    · rw [inr_map, e i (i + 1) (i + 1 + 1) rfl rfl, Preadditive.comp_add, Preadditive.comp_add, inr_map,
        ← Category.assoc ((mappingCone.inr φ).f _) ((mappingCone φ).d _ _) _, mappingCone.inr_f_d,
        ← Category.assoc ((mappingCone.inr φ).f _) (H _ _) _, inrH i]
      simp only [Category.assoc, inrH, mappingCone.inr_f_d, Preadditive.add_comp]
  · intro ψ ψ' hψ hψ' hc i j
    by_cases hij : j + 1 = i
    · subst hij
      apply cone_ext φ
      · simp only [inl_map_assoc, inlH, inlH', Preadditive.comp_neg, inl_map, reassoc_of% (hc (j + 1 + 1) (j + 1))]
      · simp only [inr_map_assoc, inrH, inrH', inr_map, reassoc_of% (hc (j + 1) j)]
    · simp [H, hij]
end Cone

section Kos
variable {ι : Type} {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]

def IsKoszulHomotopic {Z Z' : Kos ι 𝒞} (f g : Z.C ⟶ Z'.C) : Prop :=
  ∃ h : ∀ i j, Z.C.X i ⟶ Z'.C.X j, (∀ i j k, i + 1 = j → j + 1 = k → f.f j = Z.C.d j k ≫ h k j + h j i ≫ Z'.C.d i j + g.f j) ∧
    ∀ a i j, (Z.U a).f i ≫ h i j = h i j ≫ (Z'.U a).f j

theorem IsKoszulHomotopic.cone {Z Z' : Kos ι 𝒞} (f g : Z ⟶ Z') (H : IsKoszulHomotopic f.1 g.1) (k : ι) :
    IsKoszulHomotopic (Z := (Kos.cone k).obj Z) (Z' := (Kos.cone k).obj Z') ((Kos.cone k).map f).1 ((Kos.cone k).map g).1 := by
  obtain ⟨h, e, c⟩ := H
  obtain ⟨h', e', c'⟩ := cone_htpy (Z.U k) (Z'.U k) f.1 g.1 (f.2 k) (g.2 k) h e (c k)
  exact ⟨h', e', fun a => c' (Z.U a) (Z'.U a) (Z.comm k a) (Z'.comm k a) (c a)⟩

theorem IsKoszulHomotopic.cones {Z Z' : Kos ι 𝒞} (f g : Z ⟶ Z') (H : IsKoszulHomotopic f.1 g.1) (l : List ι) :
    IsKoszulHomotopic (Z := (Kos.cones l).obj Z) (Z' := (Kos.cones l).obj Z') ((Kos.cones l).map f).1 ((Kos.cones l).map g).1 := by
  induction l with
  | nil => exact H
  | cons k l ih => exact IsKoszulHomotopic.cone ((Kos.cones l).map f) ((Kos.cones l).map g) ih k

omit [HasBinaryBiproducts 𝒞] in
theorem IsKoszulHomotopic.htpy {Z Z' : Kos ι 𝒞} {f g : Z.C ⟶ Z'.C} (H : IsKoszulHomotopic f g) : Nonempty (Homotopy f g) :=
  Tot.htpy_iff.2 ⟨H.choose, H.choose_spec.1⟩

theorem cones_zero {Z Z' : Kos ι 𝒞} (f : Z ⟶ Z') (hf : f.1 = 0) (l : List ι) : ((Kos.cones l).map f).1 = 0 := by
  induction l with
  | nil => exact hf
  | cons k l ih => exact map_eq_zero _ _ _ _ (((Kos.cones l).map f).2 k) ih ih

theorem U_incl (Z : Kos ι 𝒞) (a : ι) (l : List ι) : Z.U a ≫ Z.incl l = Z.incl l ≫ ((Kos.cones l).obj Z).U a := by
  induction l with
  | nil => rw [Kos.incl.eq_1]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons k l ih =>
    rw [Kos.incl.eq_2]
    change Z.U a ≫ Z.incl l ≫ mappingCone.inr (((Kos.cones l).obj Z).U k) = (Z.incl l ≫ mappingCone.inr _) ≫
      mappingCone.map _ _ (((Kos.cones l).obj Z).U a) (((Kos.cones l).obj Z).U a) (((Kos.cones l).obj Z).comm k a)
    rw [← Category.assoc, ih, Category.assoc, Category.assoc, inr_comp_map]

theorem U_incl_null (Z : Kos ι 𝒞) {a : ι} {l : List ι} (ha : a ∈ l) : Nonempty (Homotopy (Z.U a ≫ Z.incl l) 0) := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons k l ih =>
    show Nonempty (Homotopy (Z.U a ≫ Z.incl l ≫ mappingCone.inr (((Kos.cones l).obj Z).U k))
      (0 : Z.C ⟶ mappingCone (((Kos.cones l).obj Z).U k)))
    rcases List.mem_cons.1 ha with rfl | hl
    · rw [← Category.assoc, U_incl, Category.assoc]
      exact ⟨((inr_null (((Kos.cones l).obj Z).U a)).some.compLeft (Z.incl l)).trans (.ofEq (by simp))⟩
    · rw [← Category.assoc]
      exact ⟨((ih hl).some.compRight _).trans (.ofEq (by simp))⟩

omit [HasBinaryBiproducts 𝒞] in
theorem IsKoszulHomotopic.ofNat {Λ : Type} [CommRing Λ] [Linear Λ 𝒞] {F : 𝒞 ⥤ 𝒞} [F.Additive] (U : ι → (onComplexes F ⟶ onComplexes F))
    (hc : ∀ a b, U a ≫ U b = U b ≫ U a) (s : ι → Λ) (η : ι → (F ⟶ F)) (hU : ∀ a (X : CochainComplex 𝒞 ℤ) i, ((U a).app X).f i = (η a).app (X.X i))
    {X Y : CochainComplex 𝒞 ℤ} {u v : X ⟶ Y} (H : Homotopy u v) :
    IsKoszulHomotopic (Z := (Kos.ofNat U hc s).obj X) (Z' := (Kos.ofNat U hc s).obj Y) ((onComplexes F).map u) ((onComplexes F).map v) := by
  obtain ⟨h, e⟩ := Tot.htpy_iff.1 ⟨H⟩
  refine ⟨fun i j => F.map (h i j), fun i j k hi hk => ?_, fun a i j => ?_⟩
  · change F.map (u.f j) = F.map (X.d j k) ≫ F.map (h k j) + F.map (h j i) ≫ F.map (Y.d i j) + F.map (v.f j)
    rw [e i j k hi hk]
    simp only [Functor.map_add, Functor.map_comp]
  · change ((U a).app X - s a • 𝟙 _).f i ≫ F.map (h i j) = F.map (h i j) ≫ ((U a).app Y - s a • 𝟙 _).f j
    simp only [HomologicalComplex.sub_f_apply, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, hU]
    change ((η a).app (X.X i) - s a • 𝟙 (F.obj (X.X i))) ≫ F.map (h i j) = F.map (h i j) ≫ ((η a).app (Y.X j) - s a • 𝟙 (F.obj (Y.X j)))
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
      (η a).naturality]
end Kos

section Patch
open _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K A H : Type} [Group H] [Field K] [NumberField K] [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)]
  (X : Side p K) (S : ℕ → Set (ArtinSoluble.Z.K.Pl K)) (x : StageRingProduct R →+* A) (𝔅 : ∀ i : ArtinAllFields.Pat.StageIndex₂, Set (GA K N × H × R i.1))
  (𝒜 : ℕ → Set (Pos K))

theorem patch_map_homotopic_of_forall {Y Y' : ∀ i : ArtinAllFields.Pat.StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (f g : Y ⟶ Y') (e : ∀ i, ArtinAllFields.OperatorCalculus.Htpy (f i) (g i)) :
    ArtinAllFields.OperatorCalculus.Htpy ((patchingFunctor x).map f) ((patchingFunctor x).map g) :=
  ⟨(ArtinAllFields.OperatorCalculus.tens x).F.mapHomotopy (ArtinAllFields.OperatorCalculus.htpy_piMap e).some⟩

theorem patch_htpy' {V V' : ∀ i : ArtinAllFields.Pat.StageIndex₂, RepCochainComplex (R i.1) H} (f g : V ⟶ V') (e : ∀ i, Nonempty (Homotopy (f i) (g i))) :
    ArtinAllFields.OperatorCalculus.Htpy ((patch X S x 𝔅 𝒜).map f) ((patch X S x 𝔅 𝒜).map g) :=
  patch_map_homotopic_of_forall x (fun i => (tot (chains X (S i.2) (𝔅 i) (𝒜 i.2))).map (f i)) (fun i => (tot (chains X (S i.2) (𝔅 i) (𝒜 i.2))).map (g i))
    fun i => tot_htpy _ (e i)

theorem patch_zero {V V' : ∀ i : ArtinAllFields.Pat.StageIndex₂, RepCochainComplex (R i.1) H} : (patch X S x 𝔅 𝒜).map (X := V) (Y := V') (fun _ => 0) = 0 := by
  have := Tot.pt_linear x (fun i : ArtinAllFields.Pat.StageIndex₂ => chains X (S i.2) (𝔅 i) (𝒜 i.2)) (V := V) (V' := V') (fun _ => 0) (fun _ => 0) 0 0
  simp at this
  exact this
end Patch

section Main
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {D : Num F} {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

theorem cx_map_nullHomotopic_of_forall (V : ArtinAllFields.EF.An.Places p D.K) (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A) {X Y : Tower N D.K R} (f : X ⟶ Y)
    (h : ∀ i, Nonempty (Homotopy (f i) 0)) : ArtinAllFields.OperatorCalculus.Htpy ((ArtinAllFields.EF.An.Find.cx V y x).map f) 0 := by
  have h1 : ∀ i, Nonempty (Homotopy (((D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).map f) i) 0) := fun i =>
    ⟨((par D.X (ArtinAllFields.Cx.wild p D.K) (D.stageCharacter₂ y i) (ArtinAllFields.EF.An.Find.blk N V)).mapHomotopy (h i).some).trans
      (.ofEq (Functor.map_zero _ _ _))⟩
  have h2 : ∀ i, Nonempty (Homotopy (((D.sharp y).map ((D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).map f)) i) 0) := fun i => by
    have k := IsKoszulHomotopic.cones (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) |>.map
        (((D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).map f) i))
      (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) |>.map
        (0 : (D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).obj X i ⟶ (D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).obj Y i))
      (IsKoszulHomotopic.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i)
        (fun a => (MonoidalCategory.tensoringRight _).map (D.symMod y i a)) (fun _ _ _ => rfl) (h1 i).some) Finset.univ.toList
    have z := cones_zero (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) |>.map
        (0 : (D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).obj X i ⟶ (D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).obj Y i))
      (Functor.map_zero (onComplexes (MonoidalCategory.tensorRight (D.chartMod y i))) _ _) Finset.univ.toList
    obtain ⟨t⟩ := k.htpy
    exact ⟨t.trans (.ofEq z)⟩
  have h3 := patch_htpy' D.X (D.lev S) x (fun i => idRel N (R i.1) (D.lev S i.2)) ⊥
    ((D.sharp y).map ((D.blkWild y (ArtinAllFields.EF.An.Find.blk N V)).map f)) (fun _ => 0) h2
  rw [patch_zero] at h3
  exact h3
end Main

end ArtinAllFieldsProofs.RieszNullHomotopy
