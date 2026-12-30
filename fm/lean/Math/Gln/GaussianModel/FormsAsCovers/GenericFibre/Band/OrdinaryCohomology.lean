import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.CohomologyLimitFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Rational CochainComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]

theorem exists_sumIso {X Y Z : Type*} [Category X] [Category Y] [Category Z] [Preadditive X] [Preadditive Y] [Preadditive Z] [HasFiniteBiproducts X]
    [HasFiniteBiproducts Y] [HasFiniteBiproducts Z] (F : X ⥤ Z) (H : Y ⥤ Z) [F.Additive] [H.Additive] {ι : Type} [Fintype ι] (f : ι → X) (g : ι → Y)
    (e : ∀ i, F.obj (f i) ≅ H.obj (g i)) : ∃ φ : F.obj (⨁ f) ≅ H.obj (⨁ g), ∀ i, F.map (biproduct.ι f i) ≫ φ.hom = (e i).hom ≫ H.map (biproduct.ι g i) := by
  refine ⟨F.mapBiproduct f ≪≫ biproduct.mapIso e ≪≫ (H.mapBiproduct g).symm, fun i => ?_⟩
  have a : biproduct.ι (F.obj ∘ f) i ≫ (F.mapBiproduct f).inv = F.map (biproduct.ι f i) := biproduct.ι_desc ..
  have b : biproduct.ι (H.obj ∘ g) i ≫ (H.mapBiproduct g).inv = H.map (biproduct.ι g i) := biproduct.ι_desc ..
  rw [← a, ← b, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact biproduct.ι_map_assoc (f := F.obj ∘ f) (g := H.obj ∘ g) (fun i => (e i).hom) i _

variable (𝒜 C) in
@[reducible] def twisting : Deg 𝒜 ⥤ GrMod 𝒜 C ⥤ GrMod 𝒜 C where
  obj a := GrMod.twistF 𝒜 _ a.g
  map {a b} x := twistMultiplication 𝒜 _ x.1 a.g b.g
  map_id _ := NatTrans.ext (funext fun M => GrMod.hom_ext fun _ => M.act_one _)
  map_comp {a b _} x y := NatTrans.ext <| funext fun M => GrMod.hom_ext fun d =>
    (congrArg _ (Subring.mem_center_iff.1 y.1.2 x.1.1)).trans (M.act_comp (b := d + b.g) (by rw [add_sub_add_left_eq_sub]; exact x.2) _ _).symm

instance : (twisting 𝒜 C).Additive := ⟨NatTrans.ext (funext fun M => GrMod.hom_ext fun _ => (M.act _ _).map_add ..)⟩

variable (𝒜 C) in
def onValues : Mat_ (Deg 𝒜) ⥤ GrMod 𝒜 C ⥤ GrMod 𝒜 C := matLift (twisting 𝒜 C)

variable {A A' : Mat_ (Deg 𝒜)} {M N : GrMod 𝒜 C}

def cell (A : Mat_ (Deg 𝒜)) (i : A.ι) : (twisting 𝒜 C).obj (A.X i) ⟶ (onValues 𝒜 C).obj A := biproduct.ι (fun i => (twisting 𝒜 C).obj (A.X i)) i

theorem cell_ext {f g : ((onValues 𝒜 C).obj A).obj M ⟶ N} (h : ∀ i, (cell A i).app M ≫ f = (cell A i).app M ≫ g) : f = g := by
  have := NatTrans.congr_app (biproduct.total (f := fun i => (twisting 𝒜 C).obj (A.X i))) M
  have e (f : _ ⟶ N) := (this =≫ f).trans (Category.id_comp _)
  rw [← e f, ← e g]
  simp only [NatTrans.app_sum, NatTrans.comp_app, Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_congr rfl fun i _ => _ ≫= h i

instance : ((onValues 𝒜 C).obj A).Additive := ⟨cell_ext fun i => by
  rw [Preadditive.comp_add, ← NatTrans.naturality, ← NatTrans.naturality, ← NatTrans.naturality, ← Preadditive.add_comp]; rfl⟩

@[reassoc] theorem cell_map (x : A ⟶ A') (i) :
    (cell A i).app M ≫ ((onValues 𝒜 C).map x).app M = ∑ j, ((twisting 𝒜 C).map (x i j)).app M ≫ (cell A' j).app M :=
  (NatTrans.congr_app ((biproduct.ι_matrix (fun i j => (twisting 𝒜 C).map (x i j)) i).trans biproduct.lift_eq) M).trans (NatTrans.app_sum ..)

variable (T : C ⥤ D) {T' : C ⥤ D} [T.Additive] [T'.Additive]

variable (𝒜) in
def extend : GrMod 𝒜 C ⥤ GrMod 𝒜 D := GrMod.mapCoefficientsFunctor 𝒜 T

instance : (extend 𝒜 T).Additive := inferInstanceAs (GrMod.mapCoefficientsFunctor 𝒜 T).Additive
instance [PreservesFiniteLimits T] [PreservesFiniteColimits T] : PreservesFiniteLimits (extend 𝒜 T) := inferInstanceAs (PreservesFiniteLimits (GrMod.mapCoefficientsFunctor 𝒜 T))
instance [PreservesFiniteLimits T] [PreservesFiniteColimits T] : PreservesFiniteColimits (extend 𝒜 T) :=
  inferInstanceAs (PreservesFiniteColimits (GrMod.mapCoefficientsFunctor 𝒜 T))

variable {T} in
def extendNat (ν : T ⟶ T') : extend 𝒜 T ⟶ extend 𝒜 T' := ⟨fun N => N.mapNat ν, fun _ _ f => GrMod.hom_ext fun a => ν.naturality (f.app a)⟩

theorem exists_swap (A : Mat_ (Deg 𝒜)) (M : GrMod 𝒜 C) : ∃ φ : ((onValues 𝒜 D).obj A).obj ((extend 𝒜 T).obj M) ≅ (extend 𝒜 T).obj (((onValues 𝒜 C).obj A).obj M),
    ∀ i, (cell A i).app ((extend 𝒜 T).obj M) ≫ φ.hom = (extend 𝒜 T).map ((cell A i).app M) :=
  have := Abelian.hasFiniteBiproducts (C := GrMod 𝒜 D)
  (exists_sumIso ((evaluation _ _).obj ((extend 𝒜 T).obj M)) ((evaluation _ _).obj M ⋙ extend 𝒜 T) (fun i => (twisting 𝒜 D).obj (A.X i))
    (fun i => (twisting 𝒜 C).obj (A.X i)) fun _ => .refl _).imp fun _ h i => (h i).trans (Category.id_comp _)

def swap (A : Mat_ (Deg 𝒜)) (M : GrMod 𝒜 C) := (exists_swap T A M).choose

@[reassoc] theorem cell_swap (i) : (cell A i).app ((extend 𝒜 T).obj M) ≫ (swap T A M).hom = (extend 𝒜 T).map ((cell A i).app M) :=
  (exists_swap T A M).choose_spec i

@[reassoc] theorem swap_map (m : M ⟶ N) : ((onValues 𝒜 D).obj A).map ((extend 𝒜 T).map m) ≫ (swap T A N).hom =
    (swap T A M).hom ≫ (extend 𝒜 T).map (((onValues 𝒜 C).obj A).map m) := cell_ext fun i => by
  rw [← NatTrans.naturality_assoc, cell_swap, cell_swap_assoc, ← Functor.map_comp, ← NatTrans.naturality, Functor.map_comp]; rfl

theorem swap_matrix (x : A ⟶ A') : ((onValues 𝒜 D).map x).app ((extend 𝒜 T).obj M) ≫ (swap T A' M).hom =
    (swap T A M).hom ≫ (extend 𝒜 T).map (((onValues 𝒜 C).map x).app M) := cell_ext fun i => by
  rw [cell_map_assoc, cell_swap_assoc, ← Functor.map_comp, cell_map, Functor.map_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, cell_swap, Functor.map_comp]; rfl

variable {T} in
theorem swap_nat (ν : T ⟶ T') : ((onValues 𝒜 D).obj A).map ((extendNat ν).app M) ≫ (swap T' A M).hom = (swap T A M).hom ≫ (extendNat ν).app _ :=
  cell_ext fun i => by rw [← NatTrans.naturality_assoc, cell_swap, cell_swap_assoc, NatTrans.naturality]; rfl

section
variable {K K' : CochainComplex (GrMod 𝒜 C) ℤ} {L L' : CochainComplex (GrMod 𝒜 D) ℤ}

abbrev onComplex₂ (K : CochainComplex (GrMod 𝒜 C) ℤ) := ((extend 𝒜 T).mapHomologicalComplex (.up ℤ)).obj K

variable {T}

def swapComplexIso (A : Mat_ (Deg 𝒜)) (u : L ≅ onComplex₂ T K) :
    (((onValues 𝒜 D).obj A).mapHomologicalComplex _).obj L ≅ onComplex₂ T ((((onValues 𝒜 C).obj A).mapHomologicalComplex _).obj K) :=
  Functor.mapIso _ u ≪≫ HomologicalComplex.Hom.isoOfComponents (fun n => swap T A (K.X n)) fun i j _ => (swap_map T (K.d i j)).symm

theorem swapComplexIso_f (u : L ≅ onComplex₂ T K) (n) : (swapComplexIso A u).hom.f n = ((onValues 𝒜 D).obj A).map (u.hom.f n) ≫ (swap T A (K.X n)).hom := rfl

theorem swapComplexIso_comm (x : A ⟶ A') (u : L ≅ onComplex₂ T K) : (((onValues 𝒜 D).map x).mapHomologicalComplex _).app L ≫ (swapComplexIso A' u).hom =
    (swapComplexIso A u).hom ≫ ((extend 𝒜 T).mapHomologicalComplex _).map ((((onValues 𝒜 C).map x).mapHomologicalComplex _).app K) :=
  HomologicalComplex.hom_ext _ _ fun n => (((onValues 𝒜 D).map x).naturality_assoc (u.hom.f n) _).symm.trans <|
    (_ ≫= swap_matrix T x).trans (Category.assoc ..).symm

def stepIso (x : A ⟶ A') (u : L ≅ onComplex₂ T K) : (naturalConeFunctor ((onValues 𝒜 D).map x)).obj L ≅ onComplex₂ T ((naturalConeFunctor ((onValues 𝒜 C).map x)).obj K) :=
  Iso.mk (mappingCone.map _ _ _ _ (swapComplexIso_comm x u)) (mappingCone.map _ _ _ _ (CommSq.vert_inv ⟨swapComplexIso_comm x u⟩).w)
    (by rw [← mappingCone.map_comp]; simp only [Iso.hom_inv_id]; exact mappingCone.map_id _)
    (by rw [← mappingCone.map_comp]; simp only [Iso.inv_hom_id]; exact mappingCone.map_id _) ≪≫ (mappingCone.mapHomologicalComplexIso _ (extend 𝒜 T)).symm

def Agrees (ν : T ⟶ T') (u : L ≅ onComplex₂ T K) (u' : L' ≅ onComplex₂ T' K') (l : L ⟶ L') (k : K ⟶ K') : Prop :=
  ∀ n, l.f n ≫ u'.hom.f n = u.hom.f n ≫ (extend 𝒜 T).map (k.f n) ≫ (extendNat ν).app (K'.X n)

open mappingCone in
theorem map_inv_f {X Y : Type*} [Category X] [Category Y] [Abelian X] [Abelian Y] (H : X ⥤ Y) [H.Additive] {K K' : CochainComplex X ℤ} {L L' : CochainComplex Y ℤ}
    (f : L ⟶ L') (g : K ⟶ K') (a b w) (n : ℤ) : (map f ((H.mapHomologicalComplex _).map g) a b w ≫ (mapHomologicalComplexIso g H).inv).f n =
      (fst f).1.v n (n + 1) rfl ≫ a.f _ ≫ H.map ((inl g).v (n + 1) n (by omega)) + (snd f).v n n (add_zero n) ≫ b.f n ≫ H.map ((inr g).f n) := by
  rw [ext_from_iff f (n + 1) n rfl]
  simp [mappingCone.map, mapHomologicalComplexIso, mapHomologicalComplexXIso]

theorem Agrees.step {ν : T ⟶ T'} {u : L ≅ onComplex₂ T K} {u' : L' ≅ onComplex₂ T' K'} {l k} (h : Agrees ν u u' l k) (x : A ⟶ A') :
    Agrees ν (stepIso x u) (stepIso x u') ((naturalConeFunctor _).map l) ((naturalConeFunctor _).map k) := fun n => by
  have e (A n) {Z} (z : _ ⟶ Z) : ((onValues 𝒜 D).obj A).map (l.f n) ≫ (swapComplexIso A u').hom.f n ≫ (extend 𝒜 T').map z =
      (swapComplexIso A u).hom.f n ≫ (extend 𝒜 T).map (((onValues 𝒜 C).obj A).map (k.f n) ≫ z) ≫ (extendNat ν).app Z := by
    rw [swapComplexIso_f, swapComplexIso_f, Category.assoc, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, Functor.map_comp_assoc, reassoc_of% swap_nat ν,
      swap_map_assoc, Category.assoc, Functor.map_comp_assoc, (extendNat ν).naturality z]
    rfl
  simp only [stepIso, Iso.trans_hom, Iso.symm_hom]
  rw [map_inv_f, map_inv_f, naturalConeFunctor_map_f, naturalConeFunctor_map_f, mappingCone.ext_from_iff _ (n + 1) n rfl]
  simp only [coneTerm, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
    mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero, add_zero, zero_add, ← Functor.map_comp_assoc]
  exact ⟨e _ _ _, e _ _ _⟩

variable (C) in
def product : Ordinary 𝒜 → CochainComplex (GrMod 𝒜 C) ℤ ⥤ CochainComplex (GrMod 𝒜 C) ℤ
  | [] => 𝟭 _
  | x :: V => naturalConeFunctor ((onValues 𝒜 C).map x.hom) ⋙ product V

def productIso : ∀ (V : Ordinary 𝒜) {K L}, (L ≅ onComplex₂ T K) → ((product D V).obj L ≅ onComplex₂ T ((product C V).obj K))
  | [], _, _, u => u
  | x :: V, _, _, u => productIso V (stepIso x.hom u)

theorem Agrees.product {ν : T ⟶ T'} (V : Ordinary 𝒜) {u : L ≅ onComplex₂ T K} {u' : L' ≅ onComplex₂ T' K'} {l k} (h : Agrees ν u u' l k) :
    Agrees ν (productIso V u) (productIso V u') ((product D V).map l) ((product C V).map k) := by
  induction V generalizing K K' L L' with
  | nil => exact h
  | cons x V ih => exact ih (h.step x.hom)

end

open HomologicalComplex

variable (C) in
abbrev plain (V : Ordinary 𝒜) (j : ℤ) : GrMod 𝒜 C ⥤ GrMod 𝒜 C := single _ (.up ℤ) 0 ⋙ product C V ⋙ homologyFunctor _ _ j

variable [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits T'] [PreservesFiniteColimits T'] (V : Ordinary 𝒜) (j : ℤ)

def plainIso (N : GrMod 𝒜 C) : (plain D V j).obj ((extend 𝒜 T).obj N) ≅ (extend 𝒜 T).obj ((plain C V j).obj N) :=
  (homologyFunctor _ _ j).mapIso (productIso V ((singleMapHomologicalComplex (extend 𝒜 T) (.up ℤ) 0).app N).symm) ≪≫
    (((product C V).obj ((single _ (.up ℤ) 0).obj N)).sc j).mapHomologyIso (extend 𝒜 T)

variable {T}

theorem plainIso_both (m : M ⟶ N) (ν : T ⟶ T') : (plain D V j).map ((extend 𝒜 T).map m ≫ (extendNat ν).app N) ≫ (plainIso T' V j N).hom =
    (plainIso T V j M).hom ≫ (extend 𝒜 T).map ((plain C V j).map m) ≫ (extendNat ν).app _ := by
  have h : Agrees ν ((singleMapHomologicalComplex (extend 𝒜 T) (.up ℤ) 0).app M).symm ((singleMapHomologicalComplex (extend 𝒜 T') (.up ℤ) 0).app N).symm
      ((single _ _ 0).map ((extend 𝒜 T).map m ≫ (extendNat ν).app N)) ((single _ _ 0).map m) := fun n => by
    obtain rfl | z := eq_or_ne n 0
    swap; exact (isZero_single_obj_X _ _ _ _ z).eq_of_src ..
    simp only [Iso.symm_hom, Iso.app_inv, singleMapHomologicalComplex_inv_app_self, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
      ← (extendNat ν).naturality, ← Functor.map_comp_assoc]
  have k := congrArg (homologyFunctor _ (.up ℤ) j).map (hom_ext (_ ≫ _) (_ ≫ ((extend 𝒜 T).mapHomologicalComplex _).map
    ((product C V).map ((single _ _ 0).map m)) ≫ ((extendNat ν).mapHomologicalComplex _).app _) (h.product V))
  simp only [Functor.map_comp (homologyFunctor _ _ _)] at k
  refine ((reassoc_of% k) _).trans ((_ ≫= ?_).trans (Category.assoc ..).symm)
  refine .trans (_ ≫= ?_)
    (ShortComplex.mapHomologyIso_hom_naturality_assoc ((shortComplexFunctor _ _ j).map ((product C V).map ((single _ _ 0).map m))) (extend 𝒜 T) _)
  exact ((Iso.eq_inv_comp _).1 (NatTrans.app_homology (extendNat ν) (((product C V).obj ((single _ (.up ℤ) 0).obj N)).sc j))).symm

@[reassoc] theorem plainIso_map (m : M ⟶ N) :
    (plain D V j).map ((extend 𝒜 T).map m) ≫ (plainIso T V j N).hom = (plainIso T V j M).hom ≫ (extend 𝒜 T).map ((plain C V j).map m) := by
  have e (N : GrMod 𝒜 C) : (extendNat (𝟙 T)).app N = 𝟙 _ := rfl
  simpa only [e, Category.comp_id] using plainIso_both V j m (𝟙 T)

@[reassoc] theorem plainIso_nat (ν : T ⟶ T') :
    (plain D V j).map ((extendNat ν).app N) ≫ (plainIso T' V j N).hom = (plainIso T V j N).hom ≫ (extendNat ν).app _ := by
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using plainIso_both V j (𝟙 N) ν

end FormsAsCovers.GenericFibreTheory.Bands
