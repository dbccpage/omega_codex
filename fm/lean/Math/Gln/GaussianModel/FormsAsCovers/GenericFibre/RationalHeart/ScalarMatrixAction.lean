import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.NaturalCone
import Gln.GaussianModel.Ramanujan.Descent.CutContinuity
import Mathlib.CategoryTheory.Preadditive.Mat

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Descent
open Mat_ (embedding)

section
variable {C E : Type*} [Category C] [Preadditive C] [Category E] [Preadditive E] [HasFiniteBiproducts E]

@[reducible] def matLift (F : C ⥤ E) [F.Additive] : Mat_ C ⥤ E where
  obj X := ⨁ fun i => F.obj (X.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id X := by
    ext i j
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  map_comp f g := by ext; simpa [Mat_.comp_apply] using biproduct.lift_desc.symm

instance (F : C ⥤ E) [F.Additive] : (matLift F).Additive := ⟨by intros; ext; simp⟩

def matLiftIso (F : C ⥤ E) [F.Additive] : embedding C ⋙ matLift F ≅ F :=
  NatIso.ofComponents (fun X => ⟨biproduct.π (fun _ : PUnit.{1} => F.obj X) ⟨⟩, biproduct.ι (fun _ : PUnit.{1} => F.obj X) ⟨⟩,
    by simpa using! biproduct.total (f := fun _ : PUnit.{1} => F.obj X), biproduct.ι_π_self ..⟩) fun {X Y} f =>
    show biproduct.matrix (f := fun _ : PUnit.{1} => F.obj X) (g := fun _ : PUnit.{1} => F.obj Y) (fun _ _ => F.map f) ≫ biproduct.π _ ⟨⟩ =
      biproduct.π (fun _ : PUnit.{1} => F.obj X) ⟨⟩ ≫ F.map f by ext; simp

def matSum (L : Mat_ C ⥤ E) [L.Additive] (A : Mat_ C) : L.obj A ≅ ⨁ fun i => L.obj ((embedding C).obj (A.X i)) :=
  L.mapIso A.isoBiproductEmbedding ≪≫ L.mapBiproduct _

def matUnique (L : Mat_ C ⥤ E) [L.Additive] : L ≅ matLift (embedding C ⋙ L) := NatIso.ofComponents (matSum L) fun {A A'} f => by
  classical
  rw [← Iso.inv_comp_eq]
  refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
  have : biproduct.ι _ i ≫ A.isoBiproductEmbedding.inv ≫ f ≫ A'.isoBiproductEmbedding.hom ≫ biproduct.π _ j = (embedding C).map (f i j) := by
    simp only [Mat_.isoBiproductEmbedding_inv, Mat_.isoBiproductEmbedding_hom, biproduct.lift_π, biproduct.ι_desc_assoc]
    ext; simp [Mat_.comp_apply, dite_comp, comp_dite]
  simp only [matSum, Iso.trans_inv, Iso.trans_hom, Functor.mapBiproduct_inv, Functor.mapBiproduct_hom, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
  erw [biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc]
  simp only [← L.map_comp, this]; rfl

def matExt {L L' : Mat_ C ⥤ E} [L.Additive] [L'.Additive] (e : embedding C ⋙ L ≅ embedding C ⋙ L') : L ≅ L' :=
  matUnique L ≪≫ NatIso.ofComponents (fun A => biproduct.mapIso fun i => e.app (A.X i)) (fun {A A'} f => by
    rw [biproduct.mapIso_hom, biproduct.mapIso_hom, biproduct.matrix_map, biproduct.map_matrix]
    exact congrArg _ (funext₂ fun i j => e.hom.naturality (f i j))) ≪≫ (matUnique L').symm

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]

structure Deg (𝒜 : G → σ) where
  g : G

def Deg.maps (a b : Deg 𝒜) : AddSubgroup (Subring.center B) := (AddSubgroup.ofClass (𝒜 (b.g - a.g))).comap (Subring.center B).subtype.toAddMonoidHom

instance : Category.{0} (Deg 𝒜) where
  Hom a b := a.maps b
  id a := ⟨1, show (1 : B) ∈ 𝒜 _ from (sub_self a.g).symm ▸ SetLike.one_mem_graded 𝒜⟩
  comp {a b c} x y := ⟨x.1 * y.1, show x.1.1 * y.1.1 ∈ 𝒜 _ from sub_add_sub_cancel' b.g a.g c.g ▸ SetLike.mul_mem_graded (A := 𝒜) x.2 y.2⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc ..)

instance : Preadditive (Deg 𝒜) where
  homGroup a b := inferInstanceAs (AddCommGroup (a.maps b))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add ..)

variable {r : ℕ} (𝔸 : Axes 𝒜 r) (R : Type) [Ring R]
set_option quotPrecheck false in
local notation "𝓜" => GrMod 𝒜 (ModuleCat.{0} R)
attribute [local instance] Abelian.hasFiniteBiproducts

variable (𝒜) in
@[reducible] def twists : Deg 𝒜 ⥤ 𝓜 ⥤ 𝓜 where
  obj a := GrMod.twistF 𝒜 _ a.g
  map {a b} x := twistMultiplication 𝒜 _ x.1 a.g b.g
  map_id _ := NatTrans.ext (funext fun M => GrMod.hom_ext fun _ => M.act_one _)
  map_comp {a b _} x y := NatTrans.ext <| funext fun M => GrMod.hom_ext fun d =>
    (congrArg _ (Subring.mem_center_iff.1 y.1.2 x.1.1)).trans (M.act_comp (b := d + b.g) (by rw [add_sub_add_left_eq_sub]; exact x.2) _ _).symm

instance : (twists 𝒜 R).Additive := ⟨NatTrans.ext (funext fun M => GrMod.hom_ext fun _ => (M.act _ _).map_add ..)⟩

variable (𝒜) in
def onModules : Mat_ (Deg 𝒜) ⥤ 𝓜 ⥤ 𝓜 := matLift (twists 𝒜 R)

instance : (onModules 𝒜 R).Additive := inferInstanceAs (matLift _).Additive

variable (𝒜) in
def onModulesIso : embedding _ ⋙ onModules 𝒜 R ≅ twists 𝒜 R := matLiftIso _

instance (A) : ((onModules 𝒜 R).obj A).Additive := ⟨fun {M N f g} => by
  have := NatTrans.congr_app (biproduct.total (f := fun i => (twists 𝒜 R).obj (A.X i))) N
  have e (f : M ⟶ N) := (((onModules 𝒜 R).obj A).map f ≫= this).trans (Category.comp_id _)
  rw [← e f, ← e g, ← e (f + g)]
  simp only [NatTrans.app_sum, NatTrans.comp_app, Preadditive.comp_sum, onModules, NatTrans.naturality_assoc]
  simp only [← Finset.sum_add_distrib, ← Preadditive.comp_add, ← Preadditive.add_comp]
  rfl⟩

variable {R} in
@[reducible] def onComplex (K : GradedComplex 𝒜 R) : Mat_ (Deg 𝒜) ⥤ GradedComplex 𝒜 R where
  obj A := (((onModules 𝒜 R).obj A).mapHomologicalComplex _).obj K
  map x := (((onModules 𝒜 R).map x).mapHomologicalComplex _).app K
  map_id A := HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app ((onModules 𝒜 R).map_id A) (K.X n)
  map_comp x y := HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app ((onModules 𝒜 R).map_comp x y) (K.X n)

instance (K : GradedComplex 𝒜 R) : (onComplex K).Additive := ⟨HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app (onModules 𝒜 R).map_add (K.X n)⟩

variable {R} in
def onComplexIso (K : GradedComplex 𝒜 R) (a : Deg 𝒜) : (onComplex K).obj ((embedding _).obj a) ≅ (twistComplex 𝒜 R a.g).obj K :=
  (NatIso.mapHomologicalComplex (F := (onModules 𝒜 R).obj ((embedding _).obj a)) ((onModulesIso 𝒜 R).app a) _).app K

variable {R} in
@[reassoc] theorem onComplexIso_comm (K : GradedComplex 𝒜 R) {a b : Deg 𝒜} (x : a ⟶ b) : (onComplex K).map ((embedding _).map x) ≫ (onComplexIso K b).hom =
    (onComplexIso K a).hom ≫ ((twistMultiplication 𝒜 _ x.1 a.g b.g).mapHomologicalComplex _).app K :=
  HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app ((onModulesIso 𝒜 R).hom.naturality x) (K.X n)

variable {R} in
def onComplexTwist (K : GradedComplex 𝒜 R) (g : G) : onComplex ((twistComplex 𝒜 R g).obj K) ≅ onComplex K ⋙ twistComplex 𝒜 R g :=
  let swap (a : G) : (twistComplex 𝒜 R a).obj ((twistComplex 𝒜 R g).obj K) ≅ (twistComplex 𝒜 R g).obj ((twistComplex 𝒜 R a).obj K) :=
    (NatIso.mapHomologicalComplex (F := GrMod.twistF 𝒜 _ g ⋙ GrMod.twistF 𝒜 _ a) (G := GrMod.twistF 𝒜 _ a ⋙ GrMod.twistF 𝒜 _ g)
      (NatIso.ofComponents (fun M : 𝓜 => Hom.isoMk' (fun c => castIso M (add_right_comm c a g)) fun c d _ _ =>
        Hom.cast_comm M (add_right_comm c a g) (add_right_comm d a g) rfl rfl rfl) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm) _).app K
  have := Abelian.hasFiniteBiproducts (C := GradedComplex 𝒜 R)
  matExt <| NatIso.ofComponents (fun a => onComplexIso _ a ≪≫ swap a.g ≪≫ ((twistComplex 𝒜 R g).mapIso (onComplexIso K a)).symm) fun {a b} x => by
    have : ((twistMultiplication 𝒜 _ x.1 a.g b.g).mapHomologicalComplex _).app ((twistComplex 𝒜 R g).obj K) ≫ (swap b.g).hom =
        (swap a.g).hom ≫ (twistComplex 𝒜 R g).map (((twistMultiplication 𝒜 _ x.1 a.g b.g).mapHomologicalComplex _).app K) :=
      HomologicalComplex.hom_ext _ _ fun n => GrMod.hom_ext fun c => Hom.cast_comm (K.X n) (add_right_comm c a.g g) (add_right_comm c b.g g) rfl rfl rfl
    simp only [Iso.trans_hom, Functor.comp_map, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
    rw [onComplexIso_comm_assoc, reassoc_of% this, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
    rw [Iso.eq_inv_comp, ← onComplexIso_comm_assoc, Iso.hom_inv_id, Category.comp_id]

variable [BigLength R]

instance (A) : Derives 𝔸 𝔸 ((onModules 𝒜 R).obj A) := (derives_iff ..).2 fun K z =>
  .of_iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i =>
    (((derives_iff 𝔸 𝔸 (GrMod.twistF 𝒜 _ (A.X i).g)).1 inferInstance K z).of_iso ((𝔸.Q R).mapIso (onComplexIso K (A.X i)))).eq_of_tgt ..))
    (matSum (onComplex K ⋙ 𝔸.Q R) A)

variable {R} in
@[reducible] def onLarge (X : 𝔸.Large R) : Mat_ (Deg 𝒜) ⥤ 𝔸.Large R where
  obj A := (derive 𝔸 𝔸 ((onModules 𝒜 R).obj A)).obj X
  map x := (deriveMap 𝔸 𝔸 ((onModules 𝒜 R).map x)).app X
  map_id A := (Model.strict _ _ _ X.complexIso).eq (.id _) ((onComplex X.cx).map_id A)
  map_comp x y := (Model.strict _ _ _ X.complexIso).eq ((Model.strict _ _ _ X.complexIso).comp (Model.strict _ _ _ X.complexIso)) ((onComplex X.cx).map_comp x y)

instance (X : 𝔸.Large R) : (onLarge 𝔸 X).Additive :=
  ⟨(Model.strict _ _ _ X.complexIso).eq ((Model.strict _ _ _ X.complexIso).add (Model.strict _ _ _ X.complexIso)) (onComplex X.cx).map_add⟩

def onLargeIso (a : Deg 𝒜) : derive 𝔸 𝔸 ((onModules 𝒜 R).obj ((embedding _).obj a)) ≅ 𝔸.twist R a.g :=
  (model ..).liftIso (.twist a.g) (NatIso.mapHomologicalComplex (F := (onModules 𝒜 R).obj ((embedding _).obj a)) ((onModulesIso 𝒜 R).app a) _)

def onMod : Mat_ (Deg 𝒜) ⥤ 𝔸.Mod R ⥤ 𝔸.Mod R where
  obj A := (isFin _).lift ((isFin _).ι ⋙ derive 𝔸 𝔸 ((onModules 𝒜 R).obj A)) fun X =>
    (⨁ fun i => (FinPart.map (𝔸.twist R (A.X i).g)).obj X).2.of_iso ((isFin _).ι.mapBiproduct _ ≪≫
      biproduct.mapIso (fun i => ((onLargeIso 𝔸 R (A.X i)).app X.obj).symm) ≪≫ (matSum (onLarge 𝔸 X.obj) A).symm)
  map x := ⟨fun X => ObjectProperty.homMk ((onLarge 𝔸 X.obj).map x), fun _ _ f =>
    ObjectProperty.hom_ext _ ((deriveMap 𝔸 𝔸 ((onModules 𝒜 R).map x)).naturality f.hom)⟩
  map_id A := NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ ((onLarge 𝔸 X.obj).map_id A))
  map_comp x y := NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ ((onLarge 𝔸 X.obj).map_comp x y))

instance : (onMod 𝔸 R).Additive := ⟨NatTrans.ext (funext fun X => ObjectProperty.hom_ext _ (onLarge 𝔸 X.obj).map_add)⟩

def onModIso (a : Deg 𝒜) : (onMod 𝔸 R).obj ((embedding _).obj a) ≅ FinPart.map (𝔸.twist R a.g) :=
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((onLargeIso 𝔸 R a).app X.obj)) fun f => ObjectProperty.hom_ext _ ((onLargeIso 𝔸 R a).hom.naturality f.hom)

variable {𝔸 R} {X Y Z : 𝔸.Mod R} {A A' : Mat_ (Deg 𝒜)}

theorem onModIso_comm {a b : Deg 𝒜} (x : a ⟶ b) (X : 𝔸.Mod R) :
    (((onMod 𝔸 R).map ((embedding _).map x)).app X).hom ≫ ((onModIso 𝔸 R b).hom.app X).hom =
      ((onModIso 𝔸 R a).hom.app X).hom ≫ (𝔸.mul R x.1 a.g b.g).app X.obj :=
  ((Model.strict _ _ _ X.obj.complexIso).comp (Model.strict _ _ _ X.obj.complexIso)).eq ((Model.strict _ _ _ X.obj.complexIso).comp (Strict.mul X.obj.complexIso))
    (onComplexIso_comm X.obj.cx x)

theorem onMod_zero (A) (z : IsZero X) : IsZero (((onMod 𝔸 R).obj A).obj X) :=
  FinPart.isZero_iff.2 ((derive 𝔸 𝔸 ((onModules 𝒜 R).obj A)).map_isZero (FinPart.isZero_iff.1 z))

def coneModel (x : A ⟶ A') {K} (e : X.obj ≅ (𝔸.Q R).obj K) :
    (cone (((onMod 𝔸 R).map x).app X)).obj ≅ (𝔸.Q R).obj ((Operation.cone 𝔸 ((onModules 𝒜 R).map x)).F.obj K) :=
  (coneObj _).symm ≪≫ Operation.coneIso ((onModules 𝒜 R).map x) e

theorem onMod_nine (x : A ⟶ A') (t : IsExt X Y Z) :
    IsExt (cone (((onMod 𝔸 R).map x).app X)) (cone (((onMod 𝔸 R).map x).app Y)) (cone (((onMod 𝔸 R).map x).app Z)) := by
  obtain ⟨_, _, t⟩ := FinPart.isExt_iff.1 t
  obtain ⟨S, s, ⟨e⟩⟩ := exists_splits t
  exact FinPart.isExt_iff.2 ((s.cone _).isTri.isExt.of_iso (coneModel x (ShortComplex.π₁.mapIso e)).symm
    (coneModel x (ShortComplex.π₂.mapIso e)).symm (coneModel x (ShortComplex.π₃.mapIso e)).symm)

end FormsAsCovers.GenericFibreTheory.Rational
