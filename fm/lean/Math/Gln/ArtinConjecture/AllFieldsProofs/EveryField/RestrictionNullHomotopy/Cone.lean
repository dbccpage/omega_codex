import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ConeNullhomotopicModP
open CategoryTheory CochainComplex ArtinAllFields.EF.Sh
open ArtinAllFields.OperatorCalculus (Cx)

section
variable {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {Φ Ψ : 𝒞 ⥤ Cx R} [Φ.Additive] [Ψ.Additive] (T : Φ ⟶ Ψ)

def cn : 𝒞 ⥤ Cx R where
  obj V := mappingCone (T.app V)
  map {V W} f := mappingCone.map (T.app V) (T.app W) (Φ.map f) (Ψ.map f) (T.naturality f).symm
  map_id V := by simp [mappingCone.map_id]
  map_comp {U V W} f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp ..

theorem inl_cone_map {V W : 𝒞} (f : V ⟶ W) (b c : ℤ) (h : b + -1 = c) :
    (mappingCone.inl (T.app V)).v b c h ≫ ((cn T).map f).f c = (Φ.map f).f b ≫ (mappingCone.inl (T.app W)).v b c h := by
  simp [cn, mappingCone.map]

theorem inr_cone_map {V W : 𝒞} (f : V ⟶ W) (b : ℤ) :
    (mappingCone.inr (T.app V)).f b ≫ ((cn T).map f).f b = (Ψ.map f).f b ≫ (mappingCone.inr (T.app W)).f b := by
  simp [cn, mappingCone.map]

instance : (cn T).Additive where
  map_add {V W f g} := HomologicalComplex.hom_ext _ _ fun i => by
    refine (AsCone.std (T.app V)).ext_X ?_ ?_
    · simp [AsCone.std, cn, mappingCone.map]
      erw [HomologicalComplex.add_f_apply, Preadditive.comp_add]
      simp
    · simp [AsCone.std, cn, mappingCone.map]
      erw [HomologicalComplex.add_f_apply, Preadditive.comp_add]
      simp

instance [Linear R 𝒞] [Φ.Linear R] [Ψ.Linear R] : (cn T).Linear R where
  map_smul {V W} f r := HomologicalComplex.hom_ext _ _ fun i => by
    refine (AsCone.std (T.app V)).ext_X ?_ ?_
    · simp [AsCone.std, cn, mappingCone.map]
      erw [HomologicalComplex.smul_f_apply, Linear.comp_smul]
      simp
    · simp [AsCone.std, cn, mappingCone.map]
      erw [HomologicalComplex.smul_f_apply, Linear.comp_smul]
      simp

def coneInr : Ψ ⟶ cn T where
  app V := mappingCone.inr (T.app V)
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun i => (inr_cone_map T f i).symm

section
variable (Y : 𝒞) {b c : ℤ}

def coneInl (b c : ℤ) (h : b + -1 = c) : (Φ.obj Y).X b ⟶ ((cn T).obj Y).X c := (mappingCone.inl (T.app Y)).v b c h
def coneFst (b c : ℤ) (h : b + 1 = c) : ((cn T).obj Y).X b ⟶ (Φ.obj Y).X c := (mappingCone.fst (T.app Y)).1.v b c h
def coneSnd (b : ℤ) : ((cn T).obj Y).X b ⟶ (Ψ.obj Y).X b := (mappingCone.snd (T.app Y)).v b b (add_zero b)

@[reassoc] theorem coneInl_coneFst (h h') : coneInl T Y b c h ≫ coneFst T Y c b h' = 𝟙 _ := mappingCone.inl_v_fst_v ..
@[reassoc] theorem coneInl_coneSnd (h) : coneInl T Y b c h ≫ coneSnd T Y c = 0 := mappingCone.inl_v_snd_v ..
@[reassoc] theorem coneInr_coneFst (h) : ((coneInr T).app Y).f b ≫ coneFst T Y b c h = 0 := mappingCone.inr_f_fst_v ..
@[reassoc] theorem coneInr_coneSnd : ((coneInr T).app Y).f b ≫ coneSnd T Y b = 𝟙 _ := mappingCone.inr_f_snd_v ..
theorem idC (h : b + 1 = c) (h') : coneFst T Y b c h ≫ coneInl T Y c b h' + coneSnd T Y b ≫ ((coneInr T).app Y).f b = 𝟙 _ :=
  (mappingCone.id_X (T.app Y) b c h).symm.symm
@[reassoc] theorem coneInl_naturality {Y' : 𝒞} (f : Y ⟶ Y') (h) : coneInl T Y b c h ≫ ((cn T).map f).f c = (Φ.map f).f b ≫ coneInl T Y' b c h := inl_cone_map T f b c h
@[reassoc] theorem coneInl_d {e : ℤ} (h : b + -1 = c) (h' : e + -1 = b) :
    coneInl T Y b c h ≫ ((cn T).obj Y).d c b = (T.app Y).f b ≫ ((coneInr T).app Y).f b - (Φ.obj Y).d b e ≫ coneInl T Y e b h' :=
  mappingCone.inl_v_d (T.app Y) b c e h h'

theorem inl_congr {V : CochainComplex 𝒞 ℤ} {a j : ℤ} (h : b + -1 = c) :
    coneInl T (V.X a) b (b - 1) (by omega) ≫ totOf (cn T) V a (b - 1) j = coneInl T (V.X a) b c h ≫ totOf (cn T) V a c j := by
  obtain rfl : c = b - 1 := by omega
  rfl

theorem fst_congr {V : CochainComplex 𝒞 ℤ} {a j : ℤ} (h : b + 1 = c) :
    coneFst T (V.X a) b (b + 1) rfl ≫ totOf Φ V a (b + 1) j = coneFst T (V.X a) b c h ≫ totOf Φ V a c j := by
  subst h
  rfl

end

variable (V : CochainComplex 𝒞 ℤ)

def asTot : AsCone ((totMap T).app V) ((tot (cn T)).obj V) where
  inr := (totMap (coneInr T)).app V
  inl i j := totDesc Φ i fun a b => a.negOnePow • (coneInl T (V.X a) b (b - 1) (by omega) ≫ totOf (cn T) V a (b - 1) j)
  d i j k h h' := tot_ext fun a b e => by
    have hd := coneInl_d T (V.X a) (b := b) (c := b - 1) (e := b + 1) (by omega) (by omega)
    rw [Preadditive.comp_add, totOf_totMap_assoc, totOf_totMap,
      totOf_d_assoc e (rfl : a + 1 = a + 1) (rfl : b + 1 = b + 1) h', Preadditive.add_comp, Category.assoc,
      totOf_desc (show a + 1 + b = k by omega), Linear.units_smul_comp, Category.assoc, totOf_desc (show a + (b + 1) = k by omega),
      totOf_desc_assoc e, Linear.units_smul_comp, Category.assoc, inl_congr T (b := b + 1) (c := b) (by omega),
      totOf_d (show a + (b - 1) = i by omega) (rfl : a + 1 = a + 1) (sub_add_cancel b 1) h]
    simp only [Linear.comp_units_smul, Preadditive.comp_add, smul_add, smul_smul, Int.units_mul_self, one_smul, Int.negOnePow_succ,
      Units.neg_smul, coneInl_naturality_assoc, reassoc_of% hd, Preadditive.sub_comp, Category.assoc]
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, Preadditive.comp_neg, Preadditive.comp_zsmul]
    abel
  split i j h := by
    refine ⟨totDesc (cn T) i fun a b => a.negOnePow • (coneFst T (V.X a) b (b + 1) rfl ≫ totOf Φ V a (b + 1) j),
      totDesc (cn T) i fun a b => coneSnd T (V.X a) b ≫ totOf Ψ V a b i,
      tot_ext ?_, tot_ext ?_, tot_ext ?_, tot_ext ?_, tot_ext ?_⟩ <;> intro a b e
    · rw [totOf_desc_assoc e, Linear.units_smul_comp, Category.assoc, totOf_desc (show a + (b - 1) = i by omega), Linear.comp_units_smul,
        smul_smul, Int.units_mul_self, one_smul]
      rw [fst_congr T (c := b) (sub_add_cancel b 1), coneInl_coneFst_assoc, Category.comp_id]
    · rw [totOf_totMap_assoc, totOf_desc e, coneInr_coneSnd_assoc, Category.comp_id]
    · rw [totOf_desc_assoc e, Linear.units_smul_comp, Category.assoc, totOf_desc (show a + (b - 1) = i by omega), coneInl_coneSnd_assoc]
      simp
    · rw [totOf_totMap_assoc, totOf_desc e, Linear.comp_units_smul, coneInr_coneFst_assoc]
      simp
    · rw [Preadditive.comp_add, totOf_desc_assoc e, totOf_desc_assoc e, Linear.units_smul_comp, Category.assoc,
        totOf_desc (show a + (b + 1) = j by omega), Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul, Category.assoc,
        totOf_totMap]
      rw [inl_congr T (b := b + 1) (c := b) (by omega)]
      rw [← Category.assoc, ← Category.assoc (f := coneSnd T (V.X a) b), ← Preadditive.add_comp, idC, Category.id_comp, Category.comp_id]

end

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {A : Type} [CommRing A] {κ : Type} [CommRing κ] {p : ℕ}

theorem rankAt_id_tens_pi_zero {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) (f : A →+* κ) (hp : (p : κ) = 0) (K : ∀ i : StageIndex₂, Cx (R i.1)) (n : ℤ) (h : StageRingProduct R)
    (u : IsUnit (f (x h)))
    (ev : ∀ᶠ i in StageUltrafilter₃, ∃ (a : (K i).X n ⟶ (K i).X (n - 1)) (b : (K i).X (n + 1) ⟶ (K i).X n) (g : (K i).X n ⟶ (K i).X n),
      h i • 𝟙 ((K i).X n) = a ≫ (K i).d (n - 1) n + (K i).d n (n + 1) ≫ b + (p : R i.1) • g) :
    ArtinAllFields.OperatorCalculus.RankAt f (𝟙 ((ArtinAllFields.OperatorCalculus.tens x).cx.obj (ArtinAllFields.OperatorCalculus.pi K))) n 0 := by
  let P (i : StageIndex₂) : Prop := ∃ (a : (K i).X n ⟶ (K i).X (n - 1)) (b : (K i).X (n + 1) ⟶ (K i).X n) (g : (K i).X n ⟶ (K i).X n),
      h i • 𝟙 ((K i).X n) = a ≫ (K i).d (n - 1) n + (K i).d n (n + 1) ≫ b + (p : R i.1) • g
  let h' : StageRingProduct R := fun i => if P i then h i else 0
  have ex (i) : ∃ a b g, h' i • 𝟙 ((K i).X n) = a ≫ (K i).d (n - 1) n + (K i).d n (n + 1) ≫ b + (p : R i.1) • g := by
    by_cases k : P i
    · simp only [h', if_pos k]; exact k
    · exact ⟨0, 0, 0, by simp [h', k]⟩
  choose a b g e using ex
  have hx : x h' = x h := sub_eq_zero.1 (by
    rw [← map_sub]; exact ae _ (ev.mono fun i k => by simp [h', P, k]))
  
  let a' : (ArtinAllFields.OperatorCalculus.pi K).X n ⟶ (ArtinAllFields.OperatorCalculus.pi K).X (n - 1) := ArtinAllFields.OperatorCalculus.piMod.map a
  let b' : (ArtinAllFields.OperatorCalculus.pi K).X (n + 1) ⟶ (ArtinAllFields.OperatorCalculus.pi K).X n := ArtinAllFields.OperatorCalculus.piMod.map b
  let g' : (ArtinAllFields.OperatorCalculus.pi K).X n ⟶ (ArtinAllFields.OperatorCalculus.pi K).X n := ArtinAllFields.OperatorCalculus.piMod.map g
  have eq : h' • 𝟙 ((ArtinAllFields.OperatorCalculus.pi K).X n) = a' ≫ (ArtinAllFields.OperatorCalculus.pi K).d (n - 1) n + (ArtinAllFields.OperatorCalculus.pi K).d n (n + 1) ≫ b' + (p : StageRingProduct R) • g' :=
    ModuleCat.hom_ext (LinearMap.ext fun (y : ∀ i, (K i).X n) => funext fun i => congr($(e i).hom (y i)))
  have img := congrArg (ArtinAllFields.OperatorCalculus.tens x).F.map eq
  simp only [(ArtinAllFields.OperatorCalculus.tens x).smul, Functor.map_add, Functor.map_comp, CategoryTheory.Functor.map_id, map_natCast] at img
  refine ⟨x h', by rwa [hx], (ArtinAllFields.OperatorCalculus.tens x).F.map a', (ArtinAllFields.OperatorCalculus.tens x).F.map b', 0, 0, ?_⟩
  have e0 : x h' • 𝟙 ((ArtinAllFields.OperatorCalculus.tens x).F.obj ((ArtinAllFields.OperatorCalculus.pi K).X n)) - (ArtinAllFields.OperatorCalculus.tens x).F.map a' ≫ (ArtinAllFields.OperatorCalculus.tens x).F.map ((ArtinAllFields.OperatorCalculus.pi K).d (n - 1) n) -
      (ArtinAllFields.OperatorCalculus.tens x).F.map ((ArtinAllFields.OperatorCalculus.pi K).d n (n + 1)) ≫ (ArtinAllFields.OperatorCalculus.tens x).F.map b' = (p : A) • (ArtinAllFields.OperatorCalculus.tens x).F.map g' := by
    rw [img]; abel
  have m : (p : A) • (ArtinAllFields.OperatorCalculus.tens x).F.map g' ∈ RingHom.ker f • (⊤ : Submodule A ((ArtinAllFields.OperatorCalculus.tens x).F.obj ((ArtinAllFields.OperatorCalculus.pi K).X n) ⟶ _)) :=
    Submodule.smul_mem_smul (by rw [RingHom.mem_ker, map_natCast, hp]) Submodule.mem_top
  rw [← e0] at m
  rw [Limits.zero_comp, sub_zero]
  exact m

end
end ArtinAllFieldsProofs.ConeNullhomotopicModP
