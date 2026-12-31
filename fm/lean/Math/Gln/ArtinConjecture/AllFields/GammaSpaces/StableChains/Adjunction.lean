import Gln.ArtinConjecture.AllFields.GammaSpaces.StableChains.Basis
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable (R : Type) [CommRing R]

section adj
open FinPt

lemma push_apply {V : Type} [AddCommGroup V] {K L : FinPt} [Fintype K] [DecidableEq L] (f : K ⟶ L) (v : K →₀ V) (l : L) :
    push V f v l = ∑ k with f.fn k = some l, v k := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | single k v => cases h : f.fn k <;> simp [Finsupp.single_apply, h]

lemma push_ind {V : Type} [AddCommGroup V] {K : FinPt} (s : Finset K) (v : K →₀ V) :
    push V (ind (s : Set K)) v () = ∑ k ∈ s, v k := by
  have := Fintype.ofFinite K
  exact (push_apply _ _ _).trans (Finset.sum_congr (Finset.ext fun k => (Finset.mem_filter_univ k).trans (ind_fn_eq_some _ _ _)) fun _ _ => rfl)

lemma push_ind_singleton {V : Type} [AddCommGroup V] {K : FinPt} (k : K) (v : K →₀ V) : push V (ind {k}) v () = v k := by
  simpa using push_ind {k} v

def linUnit (X : GammaSet₂) : X ⟶ (em R).obj ((lin R).obj X) where
  app K := ↾fun x => Finsupp.equivFunOnFinite.symm fun k => linMk R (X.map (ind {k}) x)
  naturality K L f := ConcreteCategory.hom_ext _ _ fun x => Finsupp.ext fun l => by
    classical
    have := Fintype.ofFinite K
    exact (linMk_map_ind R x f l).trans (push_apply f (Finsupp.equivFunOnFinite.symm fun k => linMk R (X.map (ind {k}) x)) l).symm

def linCounit (V : ModuleCat.{0} R) : (lin R).obj ((em R).obj V) ⟶ V :=
  ModuleCat.ofHom <| linDesc R (X := (em R).obj V) (fun v : Unit →₀ V => v ()) fun (v : Bool →₀ V) => by
    change push V (ind (K := .of Bool) .univ) v () = push V (ind (K := .of Bool) {true}) v () + push V (ind (K := .of Bool) {false}) v ()
    rw [push_ind_singleton, push_ind_singleton, ← Finset.coe_univ, push_ind]
    exact Fintype.sum_bool _

@[simp] lemma linCounit_mk (V : ModuleCat.{0} R) (v : ((em R).obj V).obj .one) :
    linCounit R V (linMk R v) = (show Unit →₀ V from v) () :=
  (Finsupp.linearCombination_single R (v := fun v : Unit →₀ V => v ()) 1 v).trans (one_smul _ _)

def linAdj : lin R ⊣ em R where
  unit := ⟨linUnit R, fun X Y f => GammaSet₂.hom_ext fun K x => Finsupp.ext fun k => by
    change linMk R (Y.map _ (f.app K x)) = (lin R).map f (linMk R (X.map _ x))
    simp⟩
  counit := ⟨linCounit R, fun V W f => lin_hom_ext fun v => by
    change linCounit R W ((lin R).map ((em R).map f) (linMk R v)) = f (linCounit R V (linMk R v))
    rw [lin_map_mk, linCounit_mk, linCounit_mk]; rfl⟩
  left_triangle_components X := lin_hom_ext fun (x : X.obj .one) => by
    change linCounit R _ ((lin R).map (linUnit R X) (linMk R x)) = linMk R x
    rw [lin_map_mk, linCounit_mk]
    change linMk R (X.map (ind (K := one) {()}) x) = _
    rw [ind_unit, X.map_id]; rfl
  right_triangle_components V := GammaSet₂.hom_ext fun K v => Finsupp.ext fun k =>
    (linCounit_mk R V _).trans (push_ind_singleton k v)

instance isLeftAdjoint_lin : (lin R).IsLeftAdjoint := (linAdj R).isLeftAdjoint
end adj

def alternatingFaceMapComplexMapIso {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive] :
    alternatingFaceMapComplex C ⋙ F.mapHomologicalComplex _ ≅ each _ F ⋙ alternatingFaceMapComplex E :=
  NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro _ j rfl
    simp [SimplicialObject.δ])) fun f => by ext; simp

section coef
variable {R} {S : Type} [CommRing S] (φ : R →+* S)

def linRestrict : lin R ⟶ lin S ⋙ ModuleCat.restrictScalars φ :=
  let a (X : GammaSet₂) := linDesc R (X := X) (V := (ModuleCat.restrictScalars φ).obj ((lin S).obj X)) (linMk S) (linMk_rel S)
  have h (X : GammaSet₂) (x) : a X (linMk R x) = linMk S x := linDesc_mk R _ _ _
  { app X := ConcreteCategory.ofHom (C := ModuleCat R) (a X)
    naturality X Y f := lin_hom_ext fun x => by
      change a Y ((lin R).map f (linMk R x)) = (lin S).map f (a X (linMk R x))
      rw [lin_map_mk, h, h, lin_map_mk] }

@[simp] lemma linRestrict_mk {X : GammaSet₂} (x : X.obj .one) : (linRestrict φ).app X (linMk R x) = linMk S x :=
  linDesc_mk R (V := (ModuleCat.restrictScalars φ).obj ((lin S).obj X)) _ (linMk_rel S) _

def extMk (M : ModuleCat.{0} R) : M →ₛₗ[φ] (ModuleCat.extendScalars φ).obj M :=
  (ModuleCat.semilinearMapAddEquiv φ _ _).symm ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M)

lemma extMk_map {M N : ModuleCat.{0} R} (f : M ⟶ N) (m : M) : (ModuleCat.extendScalars φ).map f (extMk φ M m) = extMk φ N (f m) := rfl

def linToExt (X : GammaSet₂) : (lin S).obj X ⟶ (ModuleCat.extendScalars φ).obj ((lin R).obj X) :=
  ModuleCat.ofHom (linDesc S (fun x => extMk φ _ (linMk R x)) fun x => by rw [linMk_rel, map_add])

lemma linToExt_mk {X : GammaSet₂} (x : X.obj .one) : linToExt φ X (linMk S x) = extMk φ _ (linMk R x) :=
  linDesc_mk S (fun x => extMk φ _ (linMk R x)) (fun x => by rw [linMk_rel, map_add]) x

instance isIso_linToExt (X : GammaSet₂) : IsIso (linToExt φ X) := by
  obtain ⟨g, hg⟩ := ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv ((lin R).obj X) ((lin S).obj X)).surjective ((linRestrict φ).app X)
  have h (x) : g (extMk φ _ (linMk R x)) = linMk S x := (ConcreteCategory.congr_hom hg (linMk R x)).trans (linRestrict_mk φ x)
  refine ⟨g, lin_hom_ext fun x => ?_, ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).injective (lin_hom_ext fun x => ?_)⟩
  · rw [ConcreteCategory.comp_apply, linToExt_mk, h]; rfl
  · exact (congrArg (linToExt φ X) (h x)).trans (linToExt_mk φ x)

def linExt : lin S ≅ lin R ⋙ ModuleCat.extendScalars φ :=
  NatIso.ofComponents (fun X => asIso (linToExt φ X)) fun {X Y} f => lin_hom_ext fun x => by
    change linToExt φ Y ((lin S).map f (linMk S x)) = (ModuleCat.extendScalars φ).map ((lin R).map f) (linToExt φ X (linMk S x))
    rw [lin_map_mk, linToExt_mk, linToExt_mk, extMk_map, lin_map_mk]

def stableChainExtendScalars : stableSimplicialChains S ≅ stableSimplicialChains R ⋙ each _ (ModuleCat.extendScalars φ) :=
  Functor.isoWhiskerLeft flatResolution ((Functor.whiskeringRight _ _ _).mapIso (linExt φ))

def stableChainRestrictScalars : stableSimplicialChains R ⟶ stableSimplicialChains S ⋙ each _ (ModuleCat.restrictScalars φ) :=
  Functor.whiskerLeft flatResolution ((Functor.whiskeringRight _ _ _).map (linRestrict φ))

lemma stableChainExtendScalars_mk {X : GSp} {n} (c : BarCell (X.obj n) n.unop.len) : ((stableChainExtendScalars φ).hom.app X).app n (stableChainMk S c) = extMk φ _ (stableChainMk R c) :=
  linToExt_mk φ _

@[simp] lemma stableChainRestrictScalars_mk {X : GSp} {n} (c : BarCell (X.obj n) n.unop.len) : ((stableChainRestrictScalars φ).app X).app n (stableChainMk R c) = stableChainMk S c :=
  linRestrict_mk φ _

instance additive_extendScalars : (ModuleCat.extendScalars.{0, 0, 0} φ).Additive :=
  (ModuleCat.extendRestrictScalarsAdj φ).left_adjoint_additive

def chainExtendScalars : ch S ≅ ch R ⋙ (ModuleCat.extendScalars φ).mapHomologicalComplex _ :=
  Functor.isoWhiskerRight (stableChainExtendScalars φ) (alternatingFaceMapComplex _) ≪≫
    Functor.isoWhiskerLeft (stableSimplicialChains R) (alternatingFaceMapComplexMapIso (ModuleCat.extendScalars φ)).symm

def chainRestrictScalars : ch R ⟶ ch S ⋙ (ModuleCat.restrictScalars φ).mapHomologicalComplex _ :=
  Functor.whiskerRight (stableChainRestrictScalars φ) (alternatingFaceMapComplex _) ≫
    Functor.whiskerLeft (stableSimplicialChains S) (alternatingFaceMapComplexMapIso (ModuleCat.restrictScalars φ)).inv

lemma chainExtendScalars_f (X : GSp) (n : ℕ) : ((chainExtendScalars φ).hom.app X).f n = ((stableChainExtendScalars φ).hom.app X).app (op ⦋n⦌) := Category.comp_id _
lemma chainRestrictScalars_f (X : GSp) (n : ℕ) : ((chainRestrictScalars φ).app X).f n = ((stableChainRestrictScalars φ).app X).app (op ⦋n⦌) := Category.comp_id _

def homologyExactIso {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] (F : C ⥤ E) [F.Additive] [F.PreservesHomology]
    {ι : Type*} (c : ComplexShape ι) (i : ι) :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.homologyFunctor E c i ≅ HomologicalComplex.homologyFunctor C c i ⋙ F :=
  Functor.isoWhiskerLeft (HomologicalComplex.shortComplexFunctor C c i) (ShortComplex.homologyFunctorIso F)

def HRestrict (i : ℕ) : H R i ⟶ H S i ⋙ ModuleCat.restrictScalars φ :=
  Functor.whiskerRight (chainRestrictScalars φ) (HomologicalComplex.homologyFunctor _ _ i) ≫
    Functor.whiskerLeft (ch S) (homologyExactIso (ModuleCat.restrictScalars φ) _ i).hom
end coef

section tensor
variable (B : SSet.{0}) (X : GSp) (n : SimplexCategoryᵒᵖ)

def stableChainTensorObj : ((stableSimplicialChains R).obj (cst.obj B ⊗ X)).obj n ≃ₗ[R] TensorProduct R (B.obj n →₀ R) (((stableSimplicialChains R).obj X).obj n) :=
  (stableChainBasis R _ n).equiv (Finsupp.basisSingleOne.tensorProduct (stableChainBasis R X n))
    ⟨fun c => (c.2.1.1, ⟨c.1, c.2.1.2, c.2.2⟩), fun c => ⟨c.2.1, (c.1, c.2.2.1), c.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma stableChainTensorObj_mk (c) : stableChainTensorObj R B X n (stableChainMk R c) =
    (Finsupp.single c.2.1.1 1 : B.obj n →₀ R) ⊗ₜ stableChainMk R (X := X) (n := n) ⟨c.1, c.2.1.2, c.2.2⟩ := by
  rw [← stableChainBasis_apply, stableChainTensorObj, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply', stableChainBasis_apply]; rfl

def stableChainTensorApp : ((stableSimplicialChains R).obj (cst.obj B ⊗ X)).obj n ≅ (ModuleCat.free R).obj (B.obj n) ⊗ ((stableSimplicialChains R).obj X).obj n :=
  (stableChainTensorObj R B X n).toModuleIso

lemma stableChainTensorApp_gen (c) : (stableChainTensorApp R B X n).hom (stableChainGenerator R c) =
    ModuleCat.freeMk (R := R) (X := B.obj n) c.2.1.1 ⊗ₜ[R] stableChainGenerator R (X := X) (n := n) ⟨c.1, c.2.1.2, c.2.2⟩ := by
  rw [stableChainGenerator_eq, stableChainGenerator_eq, map_sum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun k _ => stableChainTensorObj_mk R B X n _

def stableChainTensor : (stableSimplicialChains R).obj (cst.obj B ⊗ X) ≅ (each _ (ModuleCat.free R)).obj B ⊗ (stableSimplicialChains R).obj X :=
  NatIso.ofComponents (stableChainTensorApp R B X) fun {n m} θ => stableChain_hom_ext_generator fun c => by
    change (stableChainTensorApp R B X m).hom (((stableSimplicialChains R).obj _).map θ (stableChainGenerator R c)) =
      ((ModuleCat.free R).map (B.map θ) ⊗ₘ ((stableSimplicialChains R).obj X).map θ) ((stableChainTensorApp R B X n).hom (stableChainGenerator R c))
    rw [face_stableChainGenerator, stableChainTensorApp_gen, stableChainTensorApp_gen, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.free_map_apply, face_stableChainGenerator]
    rfl

lemma stableChainTensor_nat {A B : SSet.{0}} (u : A ⟶ B) {X Y : GSp} (f : X ⟶ Y) : (stableSimplicialChains R).map (cst.map u ⊗ₘ f) ≫ (stableChainTensor R B Y).hom =
    (stableChainTensor R A X).hom ≫ ((each _ (ModuleCat.free R)).map u ⊗ₘ (stableSimplicialChains R).map f) :=
  NatTrans.ext <| funext fun n => stableChain_hom_ext_generator fun c => by
    change (stableChainTensorApp R B Y n).hom (((stableSimplicialChains R).map (cst.map u ⊗ₘ f)).app n (stableChainGenerator R c)) =
      ((ModuleCat.free R).map (u.app n) ⊗ₘ ((stableSimplicialChains R).map f).app n) ((stableChainTensorApp R A X n).hom (stableChainGenerator R c))
    rw [map_app_stableChainGenerator, stableChainTensorApp_gen, stableChainTensorApp_gen, ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.free_map_apply, map_app_stableChainGenerator]
    rfl

def stableChainTensorLeft : tensorLeft (cst.obj B) ⋙ stableSimplicialChains R ≅ stableSimplicialChains R ⋙ tensorLeft ((each _ (ModuleCat.free R)).obj B) :=
  NatIso.ofComponents (stableChainTensor R B) fun f => by
    have := stableChainTensor_nat R (𝟙 B) f
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this

def stableChainTensorRight : cst ⋙ tensorRight X ⋙ stableSimplicialChains R ≅ each _ (ModuleCat.free R) ⋙ tensorRight ((stableSimplicialChains R).obj X) :=
  NatIso.ofComponents (stableChainTensor R · X) fun u => by
    have := stableChainTensor_nat R u (𝟙 X)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
end tensor

end ArtinAllFields.GammaSpaceModel
