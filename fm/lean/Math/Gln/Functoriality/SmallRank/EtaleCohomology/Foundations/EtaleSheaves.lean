import Mathlib
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
abbrev SmallScheme₂ : Type 1 := Scheme.{0}
abbrev Sh (Λ : Type) [CommRing Λ] (X : SmallScheme₂) := Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)
theorem shAb_aux (Λ : Type) [CommRing Λ] (X : SmallScheme₂) :
    ∃ a : Abelian (Sh Λ X), a.toPreadditive = Preadditive.fullSubcategory _ := ⟨inferInstance, rfl⟩
instance (priority := high) shAb (Λ : Type) [CommRing Λ] (X : SmallScheme₂) : Abelian (Sh Λ X) where
  toPreadditive := Preadditive.fullSubcategory _
  normalMonoOfMono := by obtain ⟨a, h⟩ := shAb_aux Λ X; exact h ▸ a.normalMonoOfMono
  normalEpiOfEpi := by obtain ⟨a, h⟩ := shAb_aux Λ X; exact h ▸ a.normalEpiOfEpi
  has_finite_products := inferInstance
  has_kernels := by obtain ⟨a, h⟩ := shAb_aux Λ X; exact h ▸ a.has_kernels
  has_cokernels := by obtain ⟨a, h⟩ := shAb_aux Λ X; exact h ▸ a.has_cokernels
attribute [scoped instance 2000] CategoryTheory.Abelian.toPreadditive
attribute [scoped instance 2000] CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
variable {X Y Z : SmallScheme₂}
def eh (V : X.Etale) : V.left ⟶ X := V.hom
instance (V : X.Etale) : Etale (eh V) := V.prop
@[simp] lemma eh_etale_mk {U : SmallScheme₂} (u : U ⟶ X) [Etale u] : eh (Scheme.Etale.mk u) = u := rfl
def etaleHomMk {U V : X.Etale} (a : U.left ⟶ V.left) (h : a ≫ eh V = eh U) : U ⟶ V :=
  MorphismProperty.Over.homMk a h trivial
@[simp] lemma eMk_left {U V : X.Etale} (a : U.left ⟶ V.left) (h : a ≫ eh V = eh U) : (etaleHomMk a h).left = a := rfl
lemma e_ext {U V : X.Etale} {a b : U ⟶ V} (h : a.left = b.left) : a = b :=
  (Scheme.Etale.forget X).map_injective (Over.OverMorphism.ext h)
lemma e_w {U V : X.Etale} (a : U ⟶ V) : a.left ≫ eh V = eh U := Over.w ((Scheme.Etale.forget X).map a)
@[simp] lemma e_comp_left {U V W : X.Etale} (a : U ⟶ V) (b : V ⟶ W) : (a ≫ b).left = a.left ≫ b.left := rfl
@[simp] lemma e_id_left (U : X.Etale) : (𝟙 U : U ⟶ U).left = 𝟙 U.left := rfl
lemma preimageIso_hom_left {U V : X.Etale}
    (e : (Scheme.Etale.forget X).obj U ≅ (Scheme.Etale.forget X).obj V) :
    ((Scheme.Etale.forgetFullyFaithful X).preimageIso e).hom.left = e.hom.left := rfl
def bcE (f : X ⟶ Y) : Y.Etale ⥤ X.Etale where
  obj V := Scheme.Etale.mk (pullback.snd (eh V) f)
  map {V W} a := etaleHomMk (pullback.map (eh V) f (eh W) f a.left (𝟙 _) (𝟙 _)
    (by simpa using (e_w a).symm) (by simp)) (pullback.lift_snd _ _ _ |>.trans (Category.comp_id _))
  map_id V := e_ext pullback.map_id
  map_comp {U V W} a b := e_ext (by
    show pullback.map (eh U) f (eh W) f (a ≫ b).left (𝟙 X) (𝟙 Y) (by simpa using (e_w (a ≫ b)).symm) (by simp) = pullback.map (eh U) f (eh V) f a.left (𝟙 X) (𝟙 Y) (by simpa using (e_w a).symm) (by simp) ≫ pullback.map (eh V) f (eh W) f b.left (𝟙 X) (𝟙 Y) (by simpa using (e_w b).symm) (by simp)
    rw [pullback.map_comp]; congr 1)
def etaleBaseChangeFst (f : X ⟶ Y) (V : Y.Etale) : ((bcE f).obj V).left ⟶ V.left := pullback.fst (eh V) f
lemma etaleBaseChange_isPullback (f : X ⟶ Y) (V : Y.Etale) :
    IsPullback (etaleBaseChangeFst f V) (eh ((bcE f).obj V)) (eh V) f := IsPullback.of_hasPullback _ _
@[reassoc] lemma etaleBaseChange_map_fst (f : X ⟶ Y) {V W : Y.Etale} (a : V ⟶ W) :
    ((bcE f).map a).left ≫ etaleBaseChangeFst f W = etaleBaseChangeFst f V ≫ a.left := pullback.lift_fst _ _ _
def etaleBaseChangeForgetIso (f : X ⟶ Y) : bcE f ⋙ Scheme.Etale.forget X ≅ Scheme.Etale.forget Y ⋙ Over.pullback f :=
  NatIso.ofComponents (fun V => Iso.refl _) (fun a => by
    apply Over.OverMorphism.ext
    simp only [Functor.comp_map, Iso.refl_hom]
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _) |>.trans (pullback.lift_snd _ _ _).symm)
instance (f : X ⟶ Y) : PreservesFiniteLimits (bcE f) := by
  have : PreservesFiniteLimits (Scheme.Etale.forget Y ⋙ Over.pullback f) := comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits (bcE f ⋙ Scheme.Etale.forget X) :=
    preservesFiniteLimits_of_natIso (etaleBaseChangeForgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Etale.forget X)
instance instHasFiniteLimitsEtale_functoriality (X : SmallScheme₂) : HasFiniteLimits X.Etale := inferInstance
instance (f : X ⟶ Y) : RepresentablyFlat (bcE f) := flat_of_preservesFiniteLimits _
lemma etaleBaseChange_coverPreserving (f : X ⟶ Y) : CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology (bcE f) := by
  constructor
  intro V S hS
  obtain ⟨ι, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  have h1 : etaleBaseChangeFst f V x ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
  simp only [Set.mem_iUnion, Set.mem_range] at h1
  obtain ⟨i, y, hy⟩ := h1
  have hp : IsPullback (etaleBaseChangeFst f (T i)) ((bcE f).map (g i)).left (g i).left (etaleBaseChangeFst f V) := by
    refine IsPullback.of_bot ?_ (etaleBaseChange_map_fst f (g i)).symm (etaleBaseChange_isPullback f V)
    rw [e_w, e_w]
    exact etaleBaseChange_isPullback f (T i)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback hp y x hy
  exact ⟨i, z, hz⟩
instance (f : X ⟶ Y) : (bcE f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _) (etaleBaseChange_coverPreserving f)
variable (Λ : Type) [CommRing Λ]
instance (priority := high) shLin : Linear Λ (Sh Λ X) :=
  inferInstanceAs (@Linear Λ _ (Sh Λ X) _ (Preadditive.fullSubcategory _))
instance (priority := high) isGrothendieckAbelian_etaleSheaf : IsGrothendieckAbelian.{0} (Sh Λ X) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{0} Λ)
instance (priority := high) shExt : HasExt.{0} (Sh Λ X) := IsGrothendieckAbelian.hasExt.{0} _
def push (f : X ⟶ Y) : Sh Λ X ⥤ Sh Λ Y := (bcE f).sheafPushforwardContinuous _ _ _
instance (f : X ⟶ Y) : PreservesLimitsOfSize.{0,0} (push Λ f) := by
  have : PreservesLimitsOfSize.{0,0} (push Λ f ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfSize.{0,0}
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (bcE f).op))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)
theorem special_adjoint_functor_theorem_grothendieckAbelian {C D : Type*} [Category* C] [Category* D] [Abelian C] [IsGrothendieckAbelian.{0} C]
    [LocallySmall.{0} D] (G : C ⥤ D) [PreservesLimitsOfSize.{0,0} G] : G.IsRightAdjoint := by
  let eC := ShrinkHoms.equivalence.{0} C
  let eD := ShrinkHoms.equivalence.{0} D
  let G' : ShrinkHoms C ⥤ ShrinkHoms D := eC.inverse ⋙ G ⋙ eD.functor
  have : PreservesLimits G' := inferInstance
  have : G'.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_isCoseparating.{0} (isCoseparator_coseparator _) _
  have h2 : (G ⋙ eD.functor).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (F := eC.functor ⋙ G')
      (Functor.isoWhiskerRight eC.unitIso.symm (G ⋙ eD.functor))
  exact Functor.isRightAdjoint_of_iso (F := (G ⋙ eD.functor) ⋙ eD.inverse)
    (Functor.isoWhiskerLeft G eD.unitIso.symm ≪≫ Functor.rightUnitor G)
instance (f : X ⟶ Y) : (push Λ f).IsRightAdjoint := special_adjoint_functor_theorem_grothendieckAbelian _
instance (f : X ⟶ Y) : ((bcE f).sheafPushforwardContinuous (ModuleCat.{0} Λ) Y.smallEtaleTopology
  X.smallEtaleTopology).IsRightAdjoint := inferInstanceAs (push Λ f).IsRightAdjoint
def pb (f : X ⟶ Y) : Sh Λ Y ⥤ Sh Λ X := (bcE f).sheafPullback _ _ _
def etalePullbackPushAdj (f : X ⟶ Y) : pb Λ f ⊣ push Λ f := (bcE f).sheafAdjunctionContinuous _ _ _
instance (f : X ⟶ Y) : (pb Λ f).IsLeftAdjoint := (etalePullbackPushAdj Λ f).isLeftAdjoint
instance (f : X ⟶ Y) : (push Λ f).Additive := Functor.additive_of_preserves_binary_products _
instance (f : X ⟶ Y) : (push Λ f).Linear Λ := ⟨fun _ _ => rfl⟩
instance (f : X ⟶ Y) : (pb Λ f).Additive := (etalePullbackPushAdj Λ f).left_adjoint_additive
instance (f : X ⟶ Y) : (pb Λ f).Linear Λ where
  map_smul {P Q} a r := ((etalePullbackPushAdj Λ f).homEquiv _ _).injective (by simp [Adjunction.homEquiv_unit])
instance (f : X ⟶ Y) : PreservesFiniteColimits (pb Λ f) := inferInstance
def stalk {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) : Sh Λ X ⥤ ModuleCat.{0} Λ :=
  (Scheme.pointSmallEtale x).sheafFiber
def elemEquiv {C : Type*} [Category* C] {F G : C ⥤ Type} (e : F ≅ G) : F.Elements ≌ G.Elements where
  functor := CategoryOfElements.map e.hom
  inverse := CategoryOfElements.map e.inv
  unitIso := NatIso.ofComponents
    (fun x => CategoryOfElements.isoMk (Iso.refl _) (by simp [CategoryOfElements.map]; rfl))
    (by intros; ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents
    (fun x => CategoryOfElements.isoMk (Iso.refl _) (by simp [CategoryOfElements.map]; rfl))
    (by intros; ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp x := by ext; exact Category.comp_id _
section points
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
def etaleBaseChangeFiberIso (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) :
    bcE f ⋙ (Scheme.pointSmallEtale x).fiber ≅ (Scheme.pointSmallEtale (x ≫ f)).fiber :=
  (Functor.associator (bcE f) (Scheme.Etale.forget X) (coyoneda.obj (op (Over.mk x)))).symm ≪≫
    Functor.isoWhiskerRight (etaleBaseChangeForgetIso f) (coyoneda.obj (op (Over.mk x))) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (Scheme.Etale.forget Y)
      ((Adjunction.compCoyonedaIso (Over.mapPullbackAdj f)).app (op (Over.mk x))).symm
instance (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{0} (bcE f ⋙ (Scheme.pointSmallEtale x).fiber).Elements :=
  initiallySmall_of_initial_of_initiallySmall (elemEquiv (etaleBaseChangeFiberIso f x)).inverse
def comapIso (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale x).comap (bcE f) (etaleBaseChange_coverPreserving f) ≅ Scheme.pointSmallEtale (x ≫ f) where
  hom := ⟨(etaleBaseChangeFiberIso f x).inv⟩
  inv := ⟨(etaleBaseChangeFiberIso f x).hom⟩
  hom_inv_id := GrothendieckTopology.Point.hom_ext (etaleBaseChangeFiberIso f x).hom_inv_id
  inv_hom_id := GrothendieckTopology.Point.hom_ext (etaleBaseChangeFiberIso f x).inv_hom_id
end points
def fiberIsoOfIso {C : Type*} [Category* C] {J : GrothendieckTopology C} {A : Type*} [Category* A]
    [HasColimitsOfSize.{0,0} A] {Φ₁ Φ₂ : GrothendieckTopology.Point.{0} J} (e : Φ₁ ≅ Φ₂) :
    Φ₂.sheafFiber (A := A) ≅ Φ₁.sheafFiber where
  hom := e.hom.sheafFiber
  inv := e.inv.sheafFiber
  hom_inv_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.inv_hom_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]
  inv_hom_id := by
    rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, e.hom_inv_id,
      GrothendieckTopology.Point.Hom.sheafFiber_id]
lemma preservesFiniteLimits_of_jointly_conservative {A B M : Type*} [Category* A] [Category* B] [Category* M] [HasFiniteLimits A]
    [HasFiniteLimits B] [HasFiniteLimits M] {ι : Type*} (F : ι → B ⥤ M)
    (hF : JointlyReflectIsomorphisms F) [∀ i, PreservesFiniteLimits (F i)]
    (G : A ⥤ B) (hG : ∀ i, PreservesFiniteLimits (G ⋙ F i)) : PreservesFiniteLimits G := by
  constructor; intro J _ _; constructor; intro K
  have : IsIso (limit.post K G) := by
    refine @JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ hF _ _ _ (fun i => ?_)
    have := hG i
    have : IsIso ((F i).map (limit.post K G) ≫ limit.post (K ⋙ G) (F i)) := by
      rw [limit.post_post]; infer_instance
    exact IsIso.of_isIso_comp_right _ (limit.post (K ⋙ G) (F i))
  exact preservesLimit_of_isIso_post G K
instance (f : X ⟶ Y) : PreservesFiniteLimits (pb Λ f) := by
  have hP := Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
  refine preservesFiniteLimits_of_jointly_conservative _ (hP.jointlyReflectIsomorphisms (ModuleCat.{0} Λ)) _ (fun Φ => ?_)
  obtain ⟨_, ⟨s⟩⟩ := Φ
  exact preservesFiniteLimits_of_natIso
    (GrothendieckTopology.Point.sheafFiberComapIso _ (bcE f) (etaleBaseChange_coverPreserving f) _)
set_option backward.isDefEq.respectTransparency false in
def etaleBaseChangeCompIso (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) : bcE g ⋙ bcE f ≅ bcE fg :=
  NatIso.ofComponents (fun V => (Scheme.Etale.forgetFullyFaithful X).preimageIso (Over.isoMk
    (IsPullback.isoPullback (f := eh V) (g := fg)
      (h ▸ (etaleBaseChange_isPullback f ((bcE g).obj V)).paste_horiz (etaleBaseChange_isPullback g V)).flip.flip) (IsPullback.isoPullback_hom_snd _)))
    (by
      intro V W a; apply e_ext
      have P : ∀ U : Z.Etale, IsPullback (etaleBaseChangeFst f ((bcE g).obj U) ≫ etaleBaseChangeFst g U)
          (eh ((bcE f).obj ((bcE g).obj U))) (eh U) fg := fun U =>
        h ▸ (etaleBaseChange_isPullback f ((bcE g).obj U)).paste_horiz (etaleBaseChange_isPullback g U)
      have : ((bcE f).map ((bcE g).map a)).left ≫ (P W).isoPullback.hom =
          (P V).isoPullback.hom ≫ ((bcE fg).map a).left := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
            show pullback.fst (eh W) fg = etaleBaseChangeFst fg W from rfl, etaleBaseChange_map_fst,
            show etaleBaseChangeFst fg V = pullback.fst (eh V) fg from rfl, IsPullback.isoPullback_hom_fst_assoc,
            etaleBaseChange_map_fst_assoc, etaleBaseChange_map_fst, Category.assoc]
        · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
            show pullback.snd (eh W) fg = eh ((bcE fg).obj W) from rfl, e_w, e_w,
            show eh ((bcE fg).obj V) = pullback.snd (eh V) fg from rfl, IsPullback.isoPullback_hom_snd]
      exact this)
def etaleBaseChangeIdIso (X : SmallScheme₂) : bcE (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V => (Scheme.Etale.forgetFullyFaithful X).preimageIso (Over.isoMk
    (@asIso _ _ _ _ (etaleBaseChangeFst (𝟙 X) V) (inferInstanceAs (IsIso (pullback.fst (eh V) (𝟙 X)))))
    (by simp [etaleBaseChangeFst, eh, bcE]; exact pullback.condition.trans (Category.comp_id _)))) (by
      intro V W a; apply e_ext
      exact etaleBaseChange_map_fst (𝟙 X) a)
def pushComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) : push Λ f ⋙ push Λ g ≅ push Λ fg :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeCompIso f g fg h) _ _ _ _
def pushId (X : SmallScheme₂) : push Λ (𝟙 X) ≅ 𝟭 _ := Functor.sheafPushforwardContinuousId' (etaleBaseChangeIdIso X) _ _
def pbComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) : pb Λ g ⋙ pb Λ f ≅ pb Λ fg :=
  (conjugateIsoEquiv (etalePullbackPushAdj Λ fg) ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f))).symm (pushComp Λ f g fg h).symm
def etalePullbackIdIso (X : SmallScheme₂) : pb Λ (𝟙 X) ≅ 𝟭 _ :=
  (conjugateIsoEquiv Adjunction.id (etalePullbackPushAdj Λ (𝟙 X))).symm (pushId Λ X).symm
def cst (X : SmallScheme₂) : ModuleCat.{0} Λ ⥤ Sh Λ X := constantSheaf _ _
def top (X : SmallScheme₂) : X.Etale := Scheme.Etale.mk (𝟙 X)
def topTerm (X : SmallScheme₂) : IsTerminal (top X) :=
  IsTerminal.ofUniqueHom (fun U => etaleHomMk (eh U) (Category.comp_id _))
    (fun U m => e_ext (by have := e_w m; exact (Category.comp_id _).symm.trans this))
def Γ' (X : SmallScheme₂) : Sh Λ X ⥤ ModuleCat.{0} Λ := sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (top X))
def cstAdj (X : SmallScheme₂) : cst Λ X ⊣ Γ' Λ X := constantSheafAdj _ _ (topTerm X)
def etaleBaseChangeTopIso (f : X ⟶ Y) : (bcE f).obj (top Y) ≅ top X :=
  IsTerminal.uniqueUpToIso (IsTerminal.isTerminalObj (bcE f) _ (topTerm Y)) (topTerm X)
def pushΓ (f : X ⟶ Y) : push Λ f ⋙ Γ' Λ Y ≅ Γ' Λ X :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ _) ((evaluation _ _).mapIso (etaleBaseChangeTopIso f).symm.op)
def constantSheafPullbackIso (f : X ⟶ Y) : cst Λ Y ⋙ pb Λ f ≅ cst Λ X :=
  (conjugateIsoEquiv (cstAdj Λ X) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f))).symm (pushΓ Λ f).symm
abbrev one (X : SmallScheme₂) : Sh Λ X := (cst Λ X).obj (ModuleCat.of Λ Λ)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section csloc
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (L : C ⥤ D)
  {S : Type*} [AddMonoid S] [HasShift C S] [HasShift D S] [HasShift E S] [L.CommShift S]
  {F G : D ⥤ E} [F.CommShift S] [G.CommShift S]
theorem csLoc (W : MorphismProperty C) [L.IsLocalization W] (τ : F ⟶ G)
    [NatTrans.CommShift (Functor.whiskerLeft L τ) S] : NatTrans.CommShift τ S := by
  refine ⟨fun a => Localization.natTrans_ext L W (fun X => ?_)⟩
  have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) a X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [← cancel_epi (F.mapIso ((L.commShiftIso a).app X)).hom]
  simp only [Functor.mapIso_hom, Iso.app_hom]
  rw [h, ← τ.naturality_assoc]
end csloc
section abstract
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  {F F' : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
def dNat (τ : F ⟶ F') : F.mapDerivedCategory ⟶ F'.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex _ ⋙ DerivedCategory.Q) (F'.mapHomologicalComplex _ ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex τ _) _)
instance commShift_mapHomologicalComplex (τ : F ⟶ F') : NatTrans.CommShift (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) ℤ where
  shift_comm a := by
    ext K n
    simp [Functor.mapHomologicalComplex_commShiftIso_eq]
theorem whiskerLeft_derivedNatTrans (τ : F ⟶ F') : Functor.whiskerLeft DerivedCategory.Q (dNat τ) =
    F.mapDerivedCategoryFactors.hom ≫ Functor.whiskerRight (NatTrans.mapHomologicalComplex τ _) DerivedCategory.Q ≫
      F'.mapDerivedCategoryFactors.inv := by
  ext K; exact Localization.liftNatTrans_app _ _ _ _ _ _ _ K
instance (τ : F ⟶ F') : NatTrans.CommShift (dNat τ) ℤ := by
  have : NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q (dNat τ)) ℤ := by
    rw [whiskerLeft_derivedNatTrans]; infer_instance
  exact csLoc DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
theorem dNat_comp (τ : F ⟶ F') {F'' : A ⥤ B} [F''.Additive] [PreservesFiniteLimits F''] [PreservesFiniteColimits F'']
    (τ' : F' ⟶ F'') : dNat τ ≫ dNat τ' = dNat (τ ≫ τ') :=
  Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => by
    have h1 := congr_app (whiskerLeft_derivedNatTrans τ) K; have h2 := congr_app (whiskerLeft_derivedNatTrans τ') K; have h3 := congr_app (whiskerLeft_derivedNatTrans (τ ≫ τ')) K
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1 h2 h3
    rw [NatTrans.comp_app, h1, h2, h3]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp]
theorem dNat_id : dNat (𝟙 F) = 𝟙 _ :=
  Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => by
    have h1 := congr_app (whiskerLeft_derivedNatTrans (𝟙 F)) K
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1
    rw [h1]; simp only [NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
    rw [CategoryTheory.Functor.map_id]; erw [Category.id_comp]; exact Iso.hom_inv_id_app _ _
def dNatIso (e : F ≅ F') : F.mapDerivedCategory ≅ F'.mapDerivedCategory where
  hom := dNat e.hom
  inv := dNat e.inv
  hom_inv_id := by rw [dNat_comp, e.hom_inv_id, dNat_id]
  inv_hom_id := by rw [dNat_comp, e.inv_hom_id, dNat_id]
variable (F) (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
instance instPreservesFiniteLimitsComp : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits _ _
instance instPreservesFiniteColimitsComp : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits _ _
def dComp : F.mapDerivedCategory ⋙ G.mapDerivedCategory ≅ (F ⋙ G).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    ((F ⋙ G).mapHomologicalComplex _ ⋙ DerivedCategory.Q) _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors)
def mapHomologicalComplexCompHom : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)).hom
theorem liftingIso_eq_mapDerivedCategoryFactors : Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) F.mapDerivedCategory =
      F.mapDerivedCategoryFactors := rfl
instance : NatTrans.CommShift (mapHomologicalComplexCompHom F G) ℤ where
  shift_comm a := by
    ext K n
    simp [mapHomologicalComplexCompHom, Functor.mapHomologicalComplex_commShiftIso_eq, Functor.commShiftIso_comp_hom_app]
theorem whiskerLeft_derivedComp : Functor.whiskerLeft DerivedCategory.Q (dComp F G).hom =
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.mapDerivedCategoryFactors.hom G.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (F.mapHomologicalComplex _) G.mapDerivedCategoryFactors.hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (mapHomologicalComplexCompHom F G) DerivedCategory.Q ≫
      (F ⋙ G).mapDerivedCategoryFactors.inv := by
  ext K
  have e : (mapHomologicalComplexCompHom F G).app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  simp [liftingIso_eq_mapDerivedCategoryFactors, e]
instance : NatTrans.CommShift (dComp F G).hom ℤ := by
  have : NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q (dComp F G).hom) ℤ := by
    rw [whiskerLeft_derivedComp]; infer_instance
  exact csLoc DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
variable (A) in
def dId : (𝟭 A).mapDerivedCategory ≅ 𝟭 _ :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    ((𝟭 A).mapHomologicalComplex _ ⋙ DerivedCategory.Q) (DerivedCategory.Q ⋙ 𝟭 _) _ _ (Iso.refl _)
variable (A) in
def mid : (𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ) ⟶ 𝟭 _ :=
  (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ)).hom
instance : NatTrans.CommShift (mid A) ℤ where
  shift_comm a := by
    ext K n
    simp [mid, Functor.mapHomologicalComplex_commShiftIso_eq]
theorem whiskerLeft_derivedId : Functor.whiskerLeft DerivedCategory.Q (dId A).hom =
    (𝟭 A).mapDerivedCategoryFactors.hom ≫ Functor.whiskerRight (mid A) DerivedCategory.Q ≫
      (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv := by
  ext K
  have e : (mid A).app K = 𝟙 K := by ext; simp [mid]
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  simp [liftingIso_eq_mapDerivedCategoryFactors, e]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
instance : NatTrans.CommShift (dId A).hom ℤ := by
  have : NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q (dId A).hom) ℤ := by
    rw [whiskerLeft_derivedId]; infer_instance
  exact csLoc DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
end abstract
variable (Λ : Type) [CommRing Λ] {W X Y Z : SmallScheme₂}
instance (X : SmallScheme₂) : HasDerivedCategory.{1} (Sh Λ X) := Classical.choice ⟨HasDerivedCategory.standard _⟩
abbrev D (X : SmallScheme₂) := DerivedCategory (Sh Λ X)
abbrev singleTerm₂ (X : SmallScheme₂) : Sh Λ X ⥤ D Λ X := DerivedCategory.singleFunctor _ 0
abbrev derivedEtalePullback (f : X ⟶ Y) : D Λ Y ⥤ D Λ X := (pb Λ f).mapDerivedCategory
def derivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) : derivedEtalePullback Λ g ⋙ derivedEtalePullback Λ f ≅ derivedEtalePullback Λ fg :=
  dComp _ _ ≪≫ dNatIso (pbComp Λ f g fg h)
def derivedPullbackIdIso (X : SmallScheme₂) : derivedEtalePullback Λ (𝟙 X) ≅ 𝟭 _ := dNatIso (etalePullbackIdIso Λ X) ≪≫ dId _
abbrev done (X : SmallScheme₂) : D Λ X := (singleTerm₂ Λ X).obj (one Λ X)
variable {Λ}
def DerivedArrowOver (f : X ⟶ Y) (n : ℤ) (K : D Λ X) (L : D Λ Y) : Type 1 := ShiftedHom ((derivedEtalePullback Λ f).obj L) K n
namespace DerivedArrowOver
variable {f : X ⟶ Y} {g : Y ⟶ Z} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
instance instAddCommGroup : AddCommGroup (DerivedArrowOver f n K L) := inferInstanceAs (AddCommGroup (ShiftedHom _ _ _))
instance instModule : Module Λ (DerivedArrowOver f n K L) := inferInstanceAs (Module Λ (ShiftedHom _ _ _))
def hom (φ : DerivedArrowOver f n K L) : ShiftedHom ((derivedEtalePullback Λ f).obj L) K n := φ
def mk (φ : ShiftedHom ((derivedEtalePullback Λ f).obj L) K n) : DerivedArrowOver f n K L := φ
def comp (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : X ⟶ Z) (k : ℤ) (h : f ≫ g = fg := by first | assumption | (simp; done) | (simp [*]; done))
    (hk : n + m = k := by omega) : DerivedArrowOver fg k K M :=
  mk ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackCompIso Λ f g fg h).inv.app M)).comp
    ((ψ.hom.map (derivedEtalePullback Λ f)).comp φ.hom hk) (add_zero k))
def ofD {K L : D Λ X} (a : ShiftedHom L K n) : DerivedArrowOver (𝟙 X) n K L :=
  mk ((ShiftedHom.mk₀ 0 rfl ((derivedPullbackIdIso Λ X).hom.app L)).comp a (add_zero n))
def ofD₀ {K L : D Λ X} (a : L ⟶ K) : DerivedArrowOver (𝟙 X) 0 K L := ofD (ShiftedHom.mk₀ 0 rfl a)
def id (K : D Λ X) : DerivedArrowOver (𝟙 X) 0 K K := ofD₀ (𝟙 K)
def cartesianArrow (f : X ⟶ Y) (L : D Λ Y) : DerivedArrowOver f 0 ((derivedEtalePullback Λ f).obj L) L := mk (ShiftedHom.mk₀ 0 rfl (𝟙 _))
def ofSh {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) : DerivedArrowOver f 0 ((singleTerm₂ Λ X).obj F) ((singleTerm₂ Λ Y).obj G) :=
  mk (ShiftedHom.mk₀ 0 rfl (((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app G ≫ (singleTerm₂ Λ X).map a))
def cst (f : X ⟶ Y) (N : ModuleCat.{0} Λ) :
    DerivedArrowOver f 0 ((singleTerm₂ Λ X).obj ((EtaleCohomologyTheory.cst Λ X).obj N)) ((singleTerm₂ Λ Y).obj ((EtaleCohomologyTheory.cst Λ Y).obj N)) :=
  ofSh ((constantSheafPullbackIso Λ f).hom.app N)
abbrev u (f : X ⟶ Y) : DerivedArrowOver f 0 (done Λ X) (done Λ Y) := cst f _
def IsCartesianOfDegree (φ : DerivedArrowOver f n K L) : Prop := IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧)
def IsPush (φ : DerivedArrowOver f n K L) : Prop := ∀ (m k : ℤ) (h : n + m = k) (M : D Λ Y),
  Function.Bijective fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f k
end DerivedArrowOver
def Bdd (K : D Λ X) : Prop := ∃ n : ℤ, K.IsGE n
abbrev EtaleHypercohomology (K : D Λ X) (n : ℤ) : Type 1 := DerivedArrowOver (𝟙 X) n K (done Λ X)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
variable (Λ) in
def uIso (f : X ⟶ Y) : (derivedEtalePullback Λ f).obj (done Λ Y) ≅ done Λ X :=
  ((pb Λ f).mapDerivedCategorySingleFunctor 0).app _ ≪≫ (singleTerm₂ Λ X).mapIso ((constantSheafPullbackIso Λ f).app _)
namespace DerivedArrowOver
variable {f : X ⟶ Y} {n m : ℤ} {K : D Λ X} {L : D Λ Y}
def act (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (k : ℤ) (h : m + n = k := by omega) : EtaleHypercohomology K k :=
  ofD ((ShiftedHom.mk₀ 0 rfl (uIso Λ f).inv).comp (φ.comp c f k).hom (add_zero k))
def Acyc (φ : DerivedArrowOver f m K L) : Prop := ∀ (n k : ℤ) (h : m + n = k), Function.Bijective fun c : EtaleHypercohomology L n => φ.act c k
end DerivedArrowOver
def AcycMap (Λ : Type) [CommRing Λ] (f : X ⟶ Y) : Prop := ∀ K : D Λ Y, Bdd K → (DerivedArrowOver.cartesianArrow f K).Acyc
class IsQuasiCompactSeparated (X : SmallScheme₂) : Prop where
  qc : CompactSpace X
  sep : X.IsSeparated
attribute [instance] IsQuasiCompactSeparated.qc IsQuasiCompactSeparated.sep
structure IsBC {X' S' S : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S} {n : ℤ}
    {K : D Λ X} {L : D Λ S} {K' : D Λ X'} {L' : D Λ S'} (φ' : DerivedArrowOver p' n K' L') (φ : DerivedArrowOver p n K L)
    (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver g 0 L' L) : Prop where
  sq : IsPullback g' p' p g
  c₁ : ψ.IsCartesianOfDegree
  c₂ : χ.IsCartesianOfDegree
  w : φ'.comp χ (g' ≫ p) n sq.w.symm = ψ.comp φ (g' ≫ p) n
def BCAlong (Λ : Type) [CommRing Λ] {S' S : SmallScheme₂} (p : X ⟶ S) (g : S' ⟶ S) : Prop :=
  ∀ ⦃X' : SmallScheme₂⦄ ⦃p' : X' ⟶ S'⦄ ⦃g' : X' ⟶ X⦄ ⦃n : ℤ⦄ ⦃K : D Λ X⦄ ⦃L : D Λ S⦄ ⦃K' : D Λ X'⦄ ⦃L' : D Λ S'⦄
    (φ' : DerivedArrowOver p' n K' L') (φ : DerivedArrowOver p n K L) (ψ : DerivedArrowOver g' 0 K' K) (χ : DerivedArrowOver g 0 L' L),
    IsBC φ' φ ψ χ → Bdd K → φ.IsPush → φ'.IsPush
def UniversalPushforwardBaseChange (Λ : Type) [CommRing Λ] {S : SmallScheme₂} (p : X ⟶ S) : Prop :=
  ∀ ⦃X₁ S₁ S' : SmallScheme₂⦄ [IsQuasiCompactSeparated S₁] [IsQuasiCompactSeparated S'] (p₁ : X₁ ⟶ S₁) (a : X₁ ⟶ X) (b : S₁ ⟶ S), IsPullback a p₁ p b →
    ∀ g : S' ⟶ S₁, BCAlong Λ p₁ g
def IsProEt {T S : SmallScheme₂} (s : T ⟶ S) : Prop :=
  ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (F : I ⥤ Over S) (π : (Functor.const I).obj (Over.mk s) ⟶ F),
    Nonempty (IsLimit (Cone.mk _ π)) ∧ ∀ i, Etale (F.obj i).hom ∧ IsAffineHom (F.obj i).hom
class SH (A : Type) [CommRing A] : Prop extends HenselianLocalRing A where
  sep : IsSepClosed (IsLocalRing.ResidueField A)
abbrev Sp (R : Type) [CommRing R] : SmallScheme₂ := Spec (CommRingCat.of R)
abbrev specMapOfRingHom₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R := Spec.map (CommRingCat.ofHom φ)
structure GPt (X : SmallScheme₂) where
  Ω : Type
  [fld : Field Ω]
  [cl : IsAlgClosed Ω]
  x : Sp Ω ⟶ X
attribute [instance] GPt.fld GPt.cl
def GPt.pt (x : GPt X) : X := x.x (IsLocalRing.closedPoint x.Ω)
def GPt.Small (x : GPt X) : Prop := IsIntegralHom (X.descResidueField (Scheme.stalkClosedPointTo x.x) |> Spec.map)
def GPt.map (x : GPt X) (f : X ⟶ Y) : GPt Y := ⟨x.Ω, x.x ≫ f⟩
def VanOn (K : D Λ X) (T : Set X) : Prop := ∀ x : GPt X, x.pt ∈ T → IsZero ((derivedEtalePullback Λ x.x).obj K)
def DerivedArrowOver.IsExt0 {j : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver j 0 K L) : Prop :=
  φ.IsCartesianOfDegree ∧ VanOn L (Set.range j)ᶜ
def IsEtaleShriek {h : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (η : K ⟶ (derivedEtalePullback Λ h).obj L) : Prop :=
  ∀ (n : ℤ) (M : D Λ Y), Function.Bijective fun a : ShiftedHom L M n =>
    (ShiftedHom.mk₀ 0 rfl η).comp (a.map (derivedEtalePullback Λ h)) (add_zero n)
structure IsAbsolutelyIntegrallyClosed {L : Type} [Field L] (η : Sp L ⟶ Y) : Prop where
  cl : IsAlgClosed L
  int : IsIntegral Y
  gen : η (IsLocalRing.closedPoint L) = genericPoint Y
  icl : ∀ (U : Y.Opens) (h : ⊤ ≤ η ⁻¹ᵁ U), IsAffineOpen U → ∀ y : L,
    ((Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ h).hom).IsIntegralElem y →
    y ∈ ((Scheme.ΓSpecIso (.of L)).hom.hom.comp (η.appLE U ⊤ h).hom).range
abbrev fn (a : X ⟶ Y) (t : Γ(Y, ⊤)) : Γ(X, ⊤) := a.appTop t
def IsAff {A S : SmallScheme₂} {ι : Type} (f : A ⟶ S) (t : ι → Γ(A, ⊤)) : Prop :=
  ∀ (T : SmallScheme₂) (g : T ⟶ S) (s : ι → Γ(T, ⊤)), ∃! a : T ⟶ A, a ≫ f = g ∧ ∀ i, fn a (t i) = s i
def IsAffineLineOver {A S : SmallScheme₂} (f : A ⟶ S) (t : Γ(A, ⊤)) : Prop := IsAff f fun _ : Unit => t
structure P1 (S : SmallScheme₂) where
  P : SmallScheme₂
  p : P ⟶ S
  A : SmallScheme₂
  j : A ⟶ P
  t : Γ(A, ⊤)
  A' : SmallScheme₂
  j' : A' ⟶ P
  t' : Γ(A', ⊤)
  [op : IsOpenImmersion j]
  [op' : IsOpenImmersion j']
  [pr : IsProper p]
  a1 : IsAffineLineOver (j ≫ p) t
  a1' : IsAffineLineOver (j' ≫ p) t'
  cov : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range j'
  ov : ∀ x, j x ∈ Set.range j' ↔ x ∈ A.basicOpen t
  ov' : ∀ x, j' x ∈ Set.range j ↔ x ∈ A'.basicOpen t'
  inv : ∀ (T : SmallScheme₂) (a : T ⟶ A) (a' : T ⟶ A'), a ≫ j = a' ≫ j' → fn a t * fn a' t' = 1
attribute [instance] P1.op P1.op' P1.pr
abbrev PullbackHypercohomologyAlong (K : D Λ X) (a : W ⟶ X) (n : ℤ) : Type 1 := EtaleHypercohomology ((derivedEtalePullback Λ a).obj K) n
def DerivedArrowOver.tr (K : D Λ X) {T T' : SmallScheme₂} (b : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (h : b ≫ a = a' := by first | assumption | (simp; done) | (simp [*]; done)) :
    DerivedArrowOver b 0 ((derivedEtalePullback Λ a').obj K) ((derivedEtalePullback Λ a).obj K) :=
  DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl ((derivedPullbackCompIso Λ b a a' h).hom.app K))
def PullbackHypercohomologyAlong.res {K : D Λ X} {T T' : SmallScheme₂} {a : T ⟶ X} {n : ℤ} (c : PullbackHypercohomologyAlong K a n) (b : T' ⟶ T) (a' : T' ⟶ X)
    (h : b ≫ a = a' := by first | assumption | (simp; done) | (simp [*]; done)) : PullbackHypercohomologyAlong K a' n := (DerivedArrowOver.tr K b a a' h).act c n
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace EtaleCohomologyTheory
section abstract
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
def dC {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : F ⋙ G ⟶ H) :
    F.mapDerivedCategory ⋙ G.mapDerivedCategory ⟶ H.mapDerivedCategory :=
  (dComp F G).hom ≫ dNat e
theorem dC_app_Q_obj {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : F ⋙ G ⟶ H) (K : CochainComplex A ℤ) :
    (dC e).app (DerivedCategory.Q.obj K) = G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e _).app K) ≫ H.mapDerivedCategoryFactors.inv.app K := by
  have h1 := congr_app (whiskerLeft_derivedComp F G) K
  have h2 := congr_app (whiskerLeft_derivedNatTrans e) K
  have e0 : (mapHomologicalComplexCompHom F G).app K = 𝟙 _ := by ext; simp [mapHomologicalComplexCompHom]
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, e0] at h1 h2
  rw [dC, NatTrans.comp_app, h1, h2]
  simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
theorem mapDerivedCategory_map_Q (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : CochainComplex A ℤ} (x : K ⟶ L) :
    F.mapDerivedCategory.map (DerivedCategory.Q.map x) = F.mapDerivedCategoryFactors.hom.app K ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex _).map x) ≫ F.mapDerivedCategoryFactors.inv.app L := by
  rw [← Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm
theorem dId_app (K : CochainComplex A ℤ) :
    (dId A).hom.app (DerivedCategory.Q.obj K) = (𝟭 A).mapDerivedCategoryFactors.hom.app K := by
  have e : (mid A).app K = 𝟙 K := by ext; simp [mid]
  have h2 := congr_app (whiskerLeft_derivedId (A := A)) K
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, e] at h2
  rw [h2]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  exact Category.comp_id _
variable {F₁ : A ⥤ B} {F₂ : B ⥤ C} {F₃ : C ⥤ D} {F₁₂ : A ⥤ C} {F₂₃ : B ⥤ D} {F₁₂₃ : A ⥤ D}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [F₃.Additive] [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [F₁₂.Additive] [PreservesFiniteLimits F₁₂] [PreservesFiniteColimits F₁₂]
  [F₂₃.Additive] [PreservesFiniteLimits F₂₃] [PreservesFiniteColimits F₂₃]
  [F₁₂₃.Additive] [PreservesFiniteLimits F₁₂₃] [PreservesFiniteColimits F₁₂₃]
theorem dC_associativity (e₁₂ : F₁ ⋙ F₂ ⟶ F₁₂) (e₂₃ : F₂ ⋙ F₃ ⟶ F₂₃) (e₁ : F₁ ⋙ F₂₃ ⟶ F₁₂₃) (e₂ : F₁₂ ⋙ F₃ ⟶ F₁₂₃)
    (h : Functor.whiskerRight e₁₂ F₃ ≫ e₂ = (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F₁ e₂₃ ≫ e₁) :
    Functor.whiskerRight (dC e₁₂) F₃.mapDerivedCategory ≫ dC e₂ =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F₁.mapDerivedCategory (dC e₂₃) ≫ dC e₁ := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have n1 := (dC e₂₃).naturality (F₁.mapDerivedCategoryFactors.hom.app K)
  have i1 : (dC e₂₃).app (F₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      (F₂.mapDerivedCategory ⋙ F₃.mapDerivedCategory).map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
      (dC e₂₃).app (DerivedCategory.Q.obj ((F₁.mapHomologicalComplex _).obj K)) ≫
      F₂₃.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app K) := by
    have := n1 =≫ F₂₃.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app K)
    simp only [Functor.comp_obj, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id] at this
    exact this.symm
  have hc : (F₃.mapHomologicalComplex (ComplexShape.up ℤ)).map ((NatTrans.mapHomologicalComplex e₁₂ _).app K) ≫
      (NatTrans.mapHomologicalComplex e₂ _).app K =
      (NatTrans.mapHomologicalComplex e₂₃ _).app ((F₁.mapHomologicalComplex _).obj K) ≫
      (NatTrans.mapHomologicalComplex e₁ _).app K := by
    ext n
    simpa using congr_app h (K.X n)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Category.id_comp, i1, dC_app_Q_obj, Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc F₂₃.mapDerivedCategory, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Iso.inv_hom_id_app_assoc,
    ← CategoryTheory.Functor.map_comp_assoc F₃.mapDerivedCategory (F₁₂.mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
  have hq := congrArg (fun x => DerivedCategory.Q.map x ≫ F₁₂₃.mapDerivedCategoryFactors.inv.app K) hc
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hq
  erw [hq]
theorem dC_eq_whiskerLeft_rightUnitor {F : A ⥤ B} {I : B ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I] (ι : I ⟶ 𝟭 B) (e : F ⋙ I ⟶ F)
    (h : e = Functor.whiskerLeft F ι ≫ (Functor.rightUnitor F).hom) :
    dC e = Functor.whiskerLeft F.mapDerivedCategory (dNat ι ≫ (dId B).hom) ≫ (Functor.rightUnitor _).hom := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have n1 := (dNat ι ≫ (dId B).hom).naturality (F.mapDerivedCategoryFactors.hom.app K)
  have i1 : (dNat ι ≫ (dId B).hom).app (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
      I.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
      (dNat ι ≫ (dId B).hom).app (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K)) ≫
      F.mapDerivedCategoryFactors.inv.app K := by
    rw [reassoc_of% n1]; simp
  have h1 := congr_app (whiskerLeft_derivedNatTrans ι) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1
  have hc : (NatTrans.mapHomologicalComplex e _).app K =
      (NatTrans.mapHomologicalComplex ι _).app ((F.mapHomologicalComplex _).obj K) := by
    ext n; subst h; simp
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, i1,
    dC_app_Q_obj, h1, dId_app, Category.assoc, Iso.inv_hom_id_app_assoc, hc]
  erw [Category.comp_id]
theorem dC_eq_whiskerRight_leftUnitor {F : A ⥤ B} {I : A ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I] (ι : I ⟶ 𝟭 A) (e : I ⋙ F ⟶ F)
    (h : e = Functor.whiskerRight ι F ≫ (Functor.leftUnitor F).hom) :
    dC e = Functor.whiskerRight (dNat ι ≫ (dId A).hom) F.mapDerivedCategory ≫ (Functor.leftUnitor _).hom := by
  refine Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K => ?_
  have h1 := congr_app (whiskerLeft_derivedNatTrans ι) K
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1
  have hc : (NatTrans.mapHomologicalComplex e _).app K =
      (F.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex ι _).app K) := by
    ext n; subst h; simp
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    dC_app_Q_obj, h1, dId_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hcQ : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e _).app K) ≫ F.mapDerivedCategoryFactors.inv.app K =
      DerivedCategory.Q.map ((F.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex ι _).app K)) ≫
        F.mapDerivedCategoryFactors.inv.app (((𝟭 A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    congrArg (fun x => DerivedCategory.Q.map x ≫ F.mapDerivedCategoryFactors.inv.app K) hc
  erw [Category.comp_id]
  rw [CategoryTheory.Functor.map_comp, mapDerivedCategory_map_Q]
  exact congrArg (fun x => F.mapDerivedCategory.map (I.mapDerivedCategoryFactors.hom.app K) ≫
    F.mapDerivedCategoryFactors.hom.app ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫ x) hcQ
end abstract
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace EtaleCohomologyTheory
section abstract
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
theorem mapDerivedCategorySingleFunctor_hom_app₂ (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : A) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app X =
      F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X) ≫
      F.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor A 0).obj X) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X) ≫
      (DerivedCategory.singleFunctorIsoCompQ B 0).inv.app (F.obj X) := by
  simp [Functor.mapDerivedCategorySingleFunctor]
theorem dC_app_singleFunctor {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : F ⋙ G ⟶ H) (X : A) :
    (dC e).app ((DerivedCategory.singleFunctor A 0).obj X) ≫ (H.mapDerivedCategorySingleFunctor 0).hom.app X =
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
      (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj X) ≫ (DerivedCategory.singleFunctor C 0).map (e.app X) := by
  have n1 := (dC e).naturality ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X)
  have n2 := (DerivedCategory.singleFunctorIsoCompQ C 0).inv.naturality (e.app X)
  have hc : (NatTrans.mapHomologicalComplex e _).app ((CochainComplex.singleFunctor A 0).obj X) ≫
      (HomologicalComplex.singleMapHomologicalComplex H _ 0).hom.app X =
      (G.mapHomologicalComplex _).map ((HomologicalComplex.singleMapHomologicalComplex F _ 0).hom.app X) ≫
      (HomologicalComplex.singleMapHomologicalComplex G _ 0).hom.app (F.obj X) ≫
      (CochainComplex.singleFunctor C 0).map (e.app X) := by
    apply HomologicalComplex.to_single_hom_ext
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.mapHomologicalComplex_map_f]
    erw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← e.naturality_assoc, Functor.comp_map, ← G.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  simp only [Functor.comp_obj, Functor.comp_map] at n1 n2
  rw [mapDerivedCategorySingleFunctor_hom_app₂, mapDerivedCategorySingleFunctor_hom_app₂, mapDerivedCategorySingleFunctor_hom_app₂, ← reassoc_of% n1, dC_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp, ← n2]
  have k1 : G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ B 0).inv.app (F.obj X)) ≫
      G.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ B 0).hom.app (F.obj X)) ≫
      G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor B 0).obj (F.obj X)) =
      G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor B 0).obj (F.obj X)) := by
    rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  have k2 : G.mapDerivedCategory.map (DerivedCategory.Q.map
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X)) ≫
      G.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor B 0).obj (F.obj X)) =
      G.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map ((G.mapHomologicalComplex _).map
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app X)) :=
    Functor.mapDerivedCategoryFactors_hom_naturality _ _
  rw [reassoc_of% k1, reassoc_of% k2]
  have hq := congrArg (fun x => DerivedCategory.Q.map x ≫ (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app (H.obj X)) hc
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hq
  erw [hq]
theorem dNatId_single {I : A ⥤ A} [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    (ι : I ⟶ 𝟭 A) (X : A) :
    (dNat ι ≫ (dId A).hom).app ((DerivedCategory.singleFunctor A 0).obj X) =
      (I.mapDerivedCategorySingleFunctor 0).hom.app X ≫ (DerivedCategory.singleFunctor A 0).map (ι.app X) := by
  have n1 := (dNat ι ≫ (dId A).hom).naturality ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X)
  have n2 := (DerivedCategory.singleFunctorIsoCompQ A 0).inv.naturality (ι.app X)
  have hc : (NatTrans.mapHomologicalComplex ι _).app ((CochainComplex.singleFunctor A 0).obj X) =
      (HomologicalComplex.singleMapHomologicalComplex I _ 0).hom.app X ≫
      (CochainComplex.singleFunctor A 0).map (ι.app X) := by
    apply HomologicalComplex.to_single_hom_ext
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    erw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    erw [ι.naturality]
    simp
  have h1 := congr_app (whiskerLeft_derivedNatTrans ι) ((CochainComplex.singleFunctor A 0).obj X)
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_map, Functor.id_obj] at n1 n2
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app] at h1
  have key : (dNat ι ≫ (dId A).hom).app ((DerivedCategory.singleFunctor A 0).obj X) =
      I.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ A 0).hom.app X) ≫
      (dNat ι ≫ (dId A).hom).app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor A 0).obj X)) ≫
      (DerivedCategory.singleFunctorIsoCompQ A 0).inv.app X := by
    rw [reassoc_of% n1, Iso.hom_inv_id_app, Category.comp_id]
  rw [key, mapDerivedCategorySingleFunctor_hom_app₂]
  simp only [Category.assoc]
  rw [← n2, NatTrans.comp_app, h1, dId_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  have hq := congrArg (fun x => DerivedCategory.Q.map x ≫ (DerivedCategory.singleFunctorIsoCompQ A 0).inv.app X) hc
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hq
  erw [hq]
end abstract
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z W : SmallScheme₂}
lemma etaleBaseChange_hom_ext (f : X ⟶ Y) {V : Y.Etale} {T : SmallScheme₂} {c d : T ⟶ ((bcE f).obj V).left}
    (h1 : c ≫ etaleBaseChangeFst f V = d ≫ etaleBaseChangeFst f V) (h2 : c ≫ eh ((bcE f).obj V) = d ≫ eh ((bcE f).obj V)) :
    c = d := pullback.hom_ext h1 h2
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)] lemma etaleBaseChangeCompIso_hom_fst (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (V : Z.Etale) : ((etaleBaseChangeCompIso f g fg h).hom.app V).left ≫ etaleBaseChangeFst fg V =
      etaleBaseChangeFst f ((bcE g).obj V) ≫ etaleBaseChangeFst g V :=
  IsPullback.isoPullback_hom_fst _
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)] lemma etaleBaseChangeCompIso_inv_fst (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg)
    (V : Z.Etale) : ((etaleBaseChangeCompIso f g fg h).inv.app V).left ≫ etaleBaseChangeFst f ((bcE g).obj V) ≫ etaleBaseChangeFst g V =
      etaleBaseChangeFst fg V := by
  rw [← etaleBaseChangeCompIso_hom_fst f g fg h V, ← Category.assoc, ← e_comp_left, Iso.inv_hom_id_app]; rfl
@[simp] lemma etaleBaseChangeIdIso_hom_left (V : X.Etale) : ((etaleBaseChangeIdIso X).hom.app V).left = etaleBaseChangeFst (𝟙 X) V := rfl
@[reassoc (attr := simp)] lemma etaleBaseChangeIdIso_inv_fst (V : X.Etale) :
    ((etaleBaseChangeIdIso X).inv.app V).left ≫ etaleBaseChangeFst (𝟙 X) V = 𝟙 _ := by
  rw [← etaleBaseChangeIdIso_hom_left, ← e_comp_left, Iso.inv_hom_id_app]; rfl
set_option backward.isDefEq.respectTransparency false in
lemma etaleBaseChangeCompIso_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) (fg : X ⟶ Z) (gk : Y ⟶ W) (fgk : X ⟶ W)
    (h₁ : g ≫ k = gk) (h₂ : f ≫ gk = fgk) (h₃ : f ≫ g = fg) (h₄ : fg ≫ k = fgk) (V : W.Etale) :
    (bcE f).map ((etaleBaseChangeCompIso g k gk h₁).hom.app V) ≫ (etaleBaseChangeCompIso f gk fgk h₂).hom.app V =
      (etaleBaseChangeCompIso f g fg h₃).hom.app ((bcE k).obj V) ≫ (etaleBaseChangeCompIso fg k fgk h₄).hom.app V := by
  apply e_ext; apply etaleBaseChange_hom_ext
  · simp only [e_comp_left, Category.assoc, etaleBaseChangeCompIso_hom_fst, etaleBaseChange_map_fst_assoc, etaleBaseChangeCompIso_hom_fst_assoc]
    rfl
  · simp only [e_comp_left, Category.assoc, e_w]
set_option backward.isDefEq.respectTransparency false in
lemma etaleBaseChangeCompIso_id_right (f : X ⟶ Y) (h : f ≫ 𝟙 Y = f) (V : Y.Etale) :
    (etaleBaseChangeCompIso f (𝟙 Y) f h).hom.app V = (bcE f).map ((etaleBaseChangeIdIso Y).hom.app V) := by
  apply e_ext; apply etaleBaseChange_hom_ext
  · exact (etaleBaseChangeCompIso_hom_fst f (𝟙 Y) f h V).trans (etaleBaseChange_map_fst f ((etaleBaseChangeIdIso Y).hom.app V)).symm
  · simp only [e_w]
set_option backward.isDefEq.respectTransparency false in
lemma etaleBaseChangeCompIso_id_left (f : X ⟶ Y) (h : 𝟙 X ≫ f = f) (V : Y.Etale) :
    (etaleBaseChangeCompIso (𝟙 X) f f h).hom.app V = (etaleBaseChangeIdIso X).hom.app ((bcE f).obj V) := by
  apply e_ext; apply etaleBaseChange_hom_ext
  · simp only [etaleBaseChangeCompIso_hom_fst, etaleBaseChangeIdIso_hom_left]
  · simp only [e_w]
variable (Λ : Type) [CommRing Λ]
lemma pushComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (F : Sh Λ X)
    (V : Z.Etaleᵒᵖ) : ((pushComp Λ f g fg h).hom.app F).hom.app V =
      F.obj.map ((etaleBaseChangeCompIso f g fg h).inv.app V.unop).op := by
  rfl
lemma pushComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (F : Sh Λ X)
    (V : Z.Etaleᵒᵖ) : ((pushComp Λ f g fg h).inv.app F).hom.app V =
      F.obj.map ((etaleBaseChangeCompIso f g fg h).hom.app V.unop).op := by
  rfl
lemma pushId_hom_app (F : Sh Λ X) (V : X.Etaleᵒᵖ) :
    ((pushId Λ X).hom.app F).hom.app V = F.obj.map ((etaleBaseChangeIdIso X).inv.app V.unop).op := by
  rfl
lemma pushId_inv_app (F : Sh Λ X) (V : X.Etaleᵒᵖ) :
    ((pushId Λ X).inv.app F).hom.app V = F.obj.map ((etaleBaseChangeIdIso X).hom.app V.unop).op := by
  rfl
lemma shNatExt {C : Type*} [Category* C] {J : GrothendieckTopology C} {A D : Type*} [Category* A]
    [Category* D] {G H : D ⥤ Sheaf J A} {α β : G ⟶ H}
    (h : ∀ F V, (α.app F).hom.app V = (β.app F).hom.app V) : α = β :=
  NatTrans.ext (funext fun F => Sheaf.hom_ext (NatTrans.ext (funext fun V => h F V)))
lemma map_two {C M : Type*} [Category* C] [Category* M] (P : Cᵒᵖ ⥤ M) {A B D E : C}
    {a : A ⟶ B} {b : D ⟶ A} {c : E ⟶ B} {d : D ⟶ E} (h : b ≫ a = d ≫ c) :
    P.map a.op ≫ P.map b.op = P.map c.op ≫ P.map d.op := by
  rw [← P.map_comp, ← op_comp, h, op_comp, P.map_comp]
lemma conj_pbComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    conjugateEquiv (etalePullbackPushAdj Λ fg) ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f)) (pbComp Λ f g fg h).hom =
      (pushComp Λ f g fg h).inv :=
  congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)
lemma conjugateEquiv_pbId_eq_pushId_inv (X : SmallScheme₂) :
    conjugateEquiv Adjunction.id (etalePullbackPushAdj Λ (𝟙 X)) (etalePullbackIdIso Λ X).hom = (pushId Λ X).inv :=
  congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)
lemma conj_constantSheafPullbackIso (f : X ⟶ Y) :
    conjugateEquiv (cstAdj Λ X) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)) (constantSheafPullbackIso Λ f).hom = (pushΓ Λ f).inv :=
  congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _)
@[simp] lemma push_obj_map (f : X ⟶ Y) (F : Sh Λ X) {U V : Y.Etaleᵒᵖ} (a : U ⟶ V) :
    ((push Λ f).obj F).obj.map a = F.obj.map ((bcE f).map a.unop).op := rfl
@[simp] lemma push_map_app (f : X ⟶ Y) {F G : Sh Λ X} (φ : F ⟶ G) (V : Y.Etaleᵒᵖ) :
    ((push Λ f).map φ).hom.app V = φ.hom.app (op ((bcE f).obj V.unop)) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem pbComp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) (fg : X ⟶ Z) (gk : Y ⟶ W) (fgk : X ⟶ W)
    (h₁ : g ≫ k = gk) (h₂ : f ≫ gk = fgk) (h₃ : f ≫ g = fg) (h₄ : fg ≫ k = fgk) :
    Functor.whiskerRight (pbComp Λ g k gk h₁).hom (pb Λ f) ≫ (pbComp Λ f gk fgk h₂).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (pb Λ k) (pbComp Λ f g fg h₃).hom ≫
        (pbComp Λ fg k fgk h₄).hom := by
  apply (conjugateEquiv (etalePullbackPushAdj Λ fgk) (((etalePullbackPushAdj Λ k).comp (etalePullbackPushAdj Λ g)).comp (etalePullbackPushAdj Λ f))).injective
  rw [← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ gk).comp (etalePullbackPushAdj Λ f)),
    ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ k).comp ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f))),
    ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ k).comp (etalePullbackPushAdj Λ fg)),
    conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft, conjugateEquiv_associator_hom,
    conj_pbComp, conj_pbComp, conj_pbComp, conj_pbComp]
  refine shNatExt (fun F V => ?_)
  simp [pushComp_inv_app]
  exact map_two _ (etaleBaseChangeCompIso_assoc f g k fg gk fgk h₁ h₂ h₃ h₄ V.unop)
set_option backward.isDefEq.respectTransparency false in
theorem pbComp_id_right (f : X ⟶ Y) (h : f ≫ 𝟙 Y = f) :
    (pbComp Λ f (𝟙 Y) f h).hom =
      Functor.whiskerRight (etalePullbackIdIso Λ Y).hom (pb Λ f) ≫ (Functor.leftUnitor (pb Λ f)).hom := by
  apply (conjugateEquiv (etalePullbackPushAdj Λ f) ((etalePullbackPushAdj Λ (𝟙 Y)).comp (etalePullbackPushAdj Λ f))).injective
  rw [conj_pbComp, ← conjugateEquiv_comp _ (Adjunction.id.comp (etalePullbackPushAdj Λ f)),
    conjugateEquiv_whiskerRight, conjugateEquiv_leftUnitor_hom, conjugateEquiv_pbId_eq_pushId_inv]
  refine shNatExt (fun F V => ?_)
  simp [pushComp_inv_app, pushId_inv_app]
  exact congrArg (fun a => F.obj.map (Quiver.Hom.op a)) (etaleBaseChangeCompIso_id_right f h V.unop)
set_option backward.isDefEq.respectTransparency false in
theorem pbComp_id_left (f : X ⟶ Y) (h : 𝟙 X ≫ f = f) :
    (pbComp Λ (𝟙 X) f f h).hom =
      Functor.whiskerLeft (pb Λ f) (etalePullbackIdIso Λ X).hom ≫ (Functor.rightUnitor (pb Λ f)).hom := by
  apply (conjugateEquiv (etalePullbackPushAdj Λ f) ((etalePullbackPushAdj Λ f).comp (etalePullbackPushAdj Λ (𝟙 X)))).injective
  rw [conj_pbComp, ← conjugateEquiv_comp _ ((etalePullbackPushAdj Λ f).comp Adjunction.id),
    conjugateEquiv_whiskerLeft, conjugateEquiv_rightUnitor_hom, conjugateEquiv_pbId_eq_pushId_inv]
  refine shNatExt (fun F V => ?_)
  simp [pushComp_inv_app, pushId_inv_app]
  exact congrArg (fun a => F.obj.map (Quiver.Hom.op a)) (etaleBaseChangeCompIso_id_left f h V.unop)
lemma Γ'_map {F G : Sh Λ X} (φ : F ⟶ G) : (Γ' Λ X).map φ = φ.hom.app (op (top X)) := rfl
lemma pushΓ_inv_app (f : X ⟶ Y) (F : Sh Λ X) :
    (pushΓ Λ f).inv.app F = F.obj.map (etaleBaseChangeTopIso f).hom.op := rfl
set_option backward.isDefEq.respectTransparency false in
theorem constantSheafPullbackIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    Functor.whiskerRight (constantSheafPullbackIso Λ g).hom (pb Λ f) ≫ (constantSheafPullbackIso Λ f).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (cst Λ Z) (pbComp Λ f g fg h).hom ≫
        (constantSheafPullbackIso Λ fg).hom := by
  apply (conjugateEquiv (cstAdj Λ X) (((cstAdj Λ Z).comp (etalePullbackPushAdj Λ g)).comp (etalePullbackPushAdj Λ f))).injective
  rw [← conjugateEquiv_comp _ ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ f)),
    ← conjugateEquiv_comp _ ((cstAdj Λ Z).comp ((etalePullbackPushAdj Λ g).comp (etalePullbackPushAdj Λ f))),
    ← conjugateEquiv_comp _ ((cstAdj Λ Z).comp (etalePullbackPushAdj Λ fg)),
    conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft, conjugateEquiv_associator_hom,
    conj_pbComp, conj_constantSheafPullbackIso, conj_constantSheafPullbackIso, conj_constantSheafPullbackIso]
  refine NatTrans.ext (funext fun F => ?_)
  simp [pushComp_inv_app, pushΓ_inv_app, Γ'_map]
  exact map_two _ ((topTerm X).hom_ext _ _)
set_option backward.isDefEq.respectTransparency false in
theorem constantSheafPullbackIso_id (X : SmallScheme₂) :
    (constantSheafPullbackIso Λ (𝟙 X)).hom =
      Functor.whiskerLeft (cst Λ X) (etalePullbackIdIso Λ X).hom ≫ (Functor.rightUnitor (cst Λ X)).hom := by
  apply (conjugateEquiv (cstAdj Λ X) ((cstAdj Λ X).comp (etalePullbackPushAdj Λ (𝟙 X)))).injective
  rw [conj_constantSheafPullbackIso, ← conjugateEquiv_comp _ ((cstAdj Λ X).comp Adjunction.id),
    conjugateEquiv_whiskerLeft, conjugateEquiv_rightUnitor_hom, conjugateEquiv_pbId_eq_pushId_inv]
  refine NatTrans.ext (funext fun F => ?_)
  simp [pushId_inv_app, pushΓ_inv_app, Γ'_map]
  exact congrArg (fun a => F.obj.map (Quiver.Hom.op a)) ((topTerm X).hom_ext _ _)
theorem pbComp_assoc_app (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) (fg : X ⟶ Z) (gk : Y ⟶ W)
    (fgk : X ⟶ W) (h₁ : g ≫ k = gk) (h₂ : f ≫ gk = fgk) (h₃ : f ≫ g = fg) (h₄ : fg ≫ k = fgk)
    (F : Sh Λ W) :
    (pb Λ f).map ((pbComp Λ g k gk h₁).hom.app F) ≫ (pbComp Λ f gk fgk h₂).hom.app F =
      (pbComp Λ f g fg h₃).hom.app ((pb Λ k).obj F) ≫ (pbComp Λ fg k fgk h₄).hom.app F := by
  simpa using congr_app (pbComp_assoc Λ f g k fg gk fgk h₁ h₂ h₃ h₄) F
theorem constantSheafPullbackIso_comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : ModuleCat.{0} Λ) :
    (pb Λ f).map ((constantSheafPullbackIso Λ g).hom.app M) ≫ (constantSheafPullbackIso Λ f).hom.app M =
      (pbComp Λ f g fg h).hom.app ((cst Λ Z).obj M) ≫ (constantSheafPullbackIso Λ fg).hom.app M := by
  simpa using congr_app (constantSheafPullbackIso_comp Λ f g fg h) M
section stalks
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
def stalkPullbackIso₂ (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) : pb Λ f ⋙ stalk Λ x ≅ stalk Λ (x ≫ f) :=
  (GrothendieckTopology.Point.sheafFiberComapIso (Scheme.pointSmallEtale x) (bcE f) (etaleBaseChange_coverPreserving f)
    (ModuleCat.{0} Λ)).symm ≪≫ fiberIsoOfIso (comapIso f x).symm
instance (x : Spec (.of Ω) ⟶ X) : PreservesFiniteLimits (stalk Λ x) :=
  inferInstanceAs (PreservesFiniteLimits (Scheme.pointSmallEtale x).sheafFiber)
instance (x : Spec (.of Ω) ⟶ X) : PreservesColimitsOfSize.{0,0} (stalk Λ x) :=
  (Scheme.pointSmallEtale x).skyscraperSheafAdjunction.leftAdjoint_preservesColimits
instance (x : Spec (.of Ω) ⟶ X) : PreservesFiniteColimits (stalk Λ x) := inferInstance
instance (x : Spec (.of Ω) ⟶ X) : (stalk Λ x).Additive :=
  Functor.additive_of_preserves_binary_products _
end stalks
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem derivedPullbackCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (derivedPullbackCompIso Λ f g fg h).hom = dC (pbComp Λ f g fg h).hom := rfl
theorem derivedPullbackIdIso_hom (X : SmallScheme₂) : (derivedPullbackIdIso Λ X).hom = dNat (etalePullbackIdIso Λ X).hom ≫ (dId _).hom := rfl
instance (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    NatTrans.CommShift (derivedPullbackCompIso Λ f g fg h).hom ℤ := by
  rw [derivedPullbackCompIso_hom, dC]; infer_instance
instance (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    NatTrans.CommShift (derivedPullbackCompIso Λ f g fg h).inv ℤ := inferInstance
instance (X : SmallScheme₂) : NatTrans.CommShift (derivedPullbackIdIso Λ X).hom ℤ := by
  rw [derivedPullbackIdIso_hom]; infer_instance
instance (X : SmallScheme₂) : NatTrans.CommShift (derivedPullbackIdIso Λ X).inv ℤ := inferInstance
theorem derivedPullbackCompIso_assoc_app (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) (fg : X ⟶ Z) (gk : Y ⟶ W) (fgk : X ⟶ W)
    (h₁ : g ≫ k = gk) (h₂ : f ≫ gk = fgk) (h₃ : f ≫ g = fg) (h₄ : fg ≫ k = fgk) (M : D Λ W) :
    (derivedEtalePullback Λ f).map ((derivedPullbackCompIso Λ g k gk h₁).hom.app M) ≫ (derivedPullbackCompIso Λ f gk fgk h₂).hom.app M =
      (derivedPullbackCompIso Λ f g fg h₃).hom.app ((derivedEtalePullback Λ k).obj M) ≫ (derivedPullbackCompIso Λ fg k fgk h₄).hom.app M := by
  have := congr_app (dC_associativity _ _ _ _ (pbComp_assoc Λ f g k fg gk fgk h₁ h₂ h₃ h₄)) M
  simpa [derivedPullbackCompIso_hom] using this
theorem derivedPullbackCompIso_id_left_app (f : X ⟶ Y) (h : 𝟙 X ≫ f = f) (M : D Λ Y) :
    (derivedPullbackCompIso Λ (𝟙 X) f f h).hom.app M = (derivedPullbackIdIso Λ X).hom.app ((derivedEtalePullback Λ f).obj M) := by
  have := congr_app (dC_eq_whiskerLeft_rightUnitor _ _ (pbComp_id_left Λ f h)) M
  simpa [derivedPullbackCompIso_hom, derivedPullbackIdIso_hom] using this
theorem derivedPullbackCompIso_id_right_app (f : X ⟶ Y) (h : f ≫ 𝟙 Y = f) (M : D Λ Y) :
    (derivedPullbackCompIso Λ f (𝟙 Y) f h).hom.app M = (derivedEtalePullback Λ f).map ((derivedPullbackIdIso Λ Y).hom.app M) := by
  have := congr_app (dC_eq_whiskerRight_leftUnitor _ _ (pbComp_id_right Λ f h)) M
  simpa [derivedPullbackCompIso_hom, derivedPullbackIdIso_hom] using this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
namespace SH
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X Y Z X' Y' : C}
theorem comp_left {n m k : ℤ} (u : X' ⟶ X) (x : ShiftedHom X Y n) (y : ShiftedHom Y Z m) (h : m + n = k) :
    ShiftedHom.comp (show ShiftedHom X' Y n from u ≫ x) y h = u ≫ x.comp y h := by simp [ShiftedHom.comp]
theorem comp_mid {n m k : ℤ} (x : ShiftedHom X Y n) (u : Y ⟶ Y') (y : ShiftedHom Y' Z m) (h : m + n = k) :
    x.comp (show ShiftedHom Y Z m from u ≫ y) h = ShiftedHom.comp (show ShiftedHom X Y' n from x ≫ u⟦n⟧') y h := by
  simp [ShiftedHom.comp]
theorem map_left {n : ℤ} (F : C ⥤ D) [F.CommShift ℤ] (u : X' ⟶ X) (x : ShiftedHom X Y n) :
    ShiftedHom.map (show ShiftedHom X' Y n from u ≫ x) F = F.map u ≫ x.map F := by simp [ShiftedHom.map]
theorem left_mk0 (u : X' ⟶ X) (v : X ⟶ Y) :
    u ≫ ShiftedHom.mk₀ (0:ℤ) rfl v = ShiftedHom.mk₀ (0:ℤ) rfl (u ≫ v) := by simp [ShiftedHom.mk₀]
theorem mk0_comp (u : X ⟶ Y) {n : ℤ} (y : ShiftedHom Y Z n) (h : n + 0 = n) :
    (ShiftedHom.mk₀ (0:ℤ) rfl u).comp y h = u ≫ y := ShiftedHom.mk₀_comp 0 rfl u y
theorem comp_mk0 {n : ℤ} (x : ShiftedHom X Y n) (u : Y ⟶ Z) (h : 0 + n = n) :
    x.comp (ShiftedHom.mk₀ (0:ℤ) rfl u) h = x ≫ u⟦n⟧' := ShiftedHom.comp_mk₀ x 0 rfl u
theorem map_nat {n : ℤ} (x : ShiftedHom X Y n) {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift τ ℤ] : x.map F ≫ (τ.app Y)⟦n⟧' = τ.app X ≫ x.map G := by
  have := x.map_naturality τ
  rwa [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at this
theorem bij {n m k : ℤ} (u : ShiftedHom X Y n) [IsIso (u : X ⟶ Y⟦n⟧)] (h : m + n = k) :
    Function.Bijective (fun y : ShiftedHom Y Z m => u.comp y h) := by
  refine ⟨fun y₁ y₂ e => ?_, fun w => ?_⟩
  · simp only [ShiftedHom.comp] at e
    have e1 := (cancel_epi (u : X ⟶ Y⟦n⟧)).1 e
    exact (shiftFunctor C n).map_injective ((cancel_mono _).1 e1)
  · obtain ⟨y, hy⟩ := (shiftFunctor C n).map_surjective
      (inv (u : X ⟶ Y⟦n⟧) ≫ (w : X ⟶ Z⟦k⟧) ≫ (shiftFunctorAdd' C m n k h).hom.app Z)
    refine ⟨y, ?_⟩
    simp [ShiftedHom.comp, hy]
theorem isIso_of_bij {n : ℤ} (u : ShiftedHom X Y n)
    (H : ∀ J : C, Function.Bijective (fun z : Y ⟶ J => (u : X ⟶ Y⟦n⟧) ≫ z⟦n⟧')) : IsIso (u : X ⟶ Y⟦n⟧) := by
  have hn : -n + n = 0 := by omega
  obtain ⟨z, hz⟩ := (H (X⟦-n⟧)).2 ((shiftFunctorCompIsoId C (-n) n hn).inv.app X)
  simp only at hz
  refine ⟨⟨z⟦n⟧' ≫ (shiftFunctorCompIsoId C (-n) n hn).hom.app X, ?_, ?_⟩⟩
  · rw [← Category.assoc, hz, Iso.inv_hom_id_app]; rfl
  · obtain ⟨w, hw⟩ := (shiftFunctor C n).map_surjective
      (z⟦n⟧' ≫ (shiftFunctorCompIsoId C (-n) n hn).hom.app X ≫ (u : X ⟶ Y⟦n⟧))
    have hw1 : w = 𝟙 Y := (H Y).1 (by
      simp only
      rw [hw, ← Category.assoc, ← Category.assoc, hz, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
        Category.comp_id]
      exact Category.id_comp _)
    rw [Category.assoc, ← hw, hw1, CategoryTheory.Functor.map_id]
theorem isIso_comp {n m k : ℤ} (x : ShiftedHom X Y n) (y : ShiftedHom Y Z m) (h : m + n = k)
    (hx : IsIso (x : X ⟶ Y⟦n⟧)) (hy : IsIso (y : Y ⟶ Z⟦m⟧)) : IsIso (x.comp y h : X ⟶ Z⟦k⟧) := by
  unfold ShiftedHom.comp; infer_instance
theorem isIso_of_comp {n m k : ℤ} (x : ShiftedHom X Y n) (y : ShiftedHom Y Z m) (h : m + n = k)
    (hx : IsIso (x : X ⟶ Y⟦n⟧)) (hc : IsIso (x.comp y h : X ⟶ Z⟦k⟧)) : IsIso (y : Y ⟶ Z⟦m⟧) := by
  unfold ShiftedHom.comp at hc
  have : IsIso (y⟦n⟧' ≫ (shiftFunctorAdd' C m n k h).inv.app Z) := IsIso.of_isIso_comp_left (x : X ⟶ Y⟦n⟧) _
  have : IsIso ((shiftFunctor C n).map y) := IsIso.of_isIso_comp_right _ ((shiftFunctorAdd' C m n k h).inv.app Z)
  exact isIso_of_reflects_iso _ (shiftFunctor C n)
theorem isIso_map {n : ℤ} (x : ShiftedHom X Y n) (F : C ⥤ D) [F.CommShift ℤ] (hx : IsIso (x : X ⟶ Y⟦n⟧)) :
    IsIso (x.map F : F.obj X ⟶ (F.obj Y)⟦n⟧) := by
  unfold ShiftedHom.map; infer_instance
theorem isIso_mk0_iff (u : X ⟶ Y) : IsIso (ShiftedHom.mk₀ (0:ℤ) rfl u : X ⟶ Y⟦(0:ℤ)⟧) ↔ IsIso u := by
  unfold ShiftedHom.mk₀
  exact ⟨fun _ => IsIso.of_isIso_comp_right u ((shiftFunctorZero' C (0:ℤ) rfl).inv.app Y), fun _ => inferInstance⟩
end SH
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem derivedPullbackCompIso_assoc_inv_app (e : W ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) {ef fg efg} (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg)
    (h₃ : ef ≫ g = efg) (h₄ : e ≫ fg = efg) (M : D Λ Z) :
    (derivedPullbackCompIso Λ ef g efg h₃).inv.app M ≫ (derivedPullbackCompIso Λ e f ef h₁).inv.app ((derivedEtalePullback Λ g).obj M) =
      (derivedPullbackCompIso Λ e fg efg h₄).inv.app M ≫ (derivedEtalePullback Λ e).map ((derivedPullbackCompIso Λ f g fg h₂).inv.app M) := by
  have hc := derivedPullbackCompIso_assoc_app e f g ef fg efg h₂ h₄ h₁ h₃ M
  rw [← cancel_epi ((derivedPullbackCompIso Λ e f ef h₁).hom.app ((derivedEtalePullback Λ g).obj M) ≫ (derivedPullbackCompIso Λ ef g efg h₃).hom.app M)]
  conv_lhs => rw [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  conv_rhs => rw [← hc, Category.assoc, Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem derivedArrowOver_ext {φ ψ : DerivedArrowOver f n K L} (h : φ.hom = ψ.hom) : φ = ψ := h
theorem derivedArrowOver_comp_hom (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) (fg : X ⟶ Z) (k : ℤ) (h : f ≫ g = fg) (hk : n + m = k) :
    (φ.comp ψ fg k h hk).hom = (derivedPullbackCompIso Λ f g fg h).inv.app M ≫ (ψ.hom.map (derivedEtalePullback Λ f)).comp φ.hom hk :=
  SH.mk0_comp _ _ _
theorem ofD_hom {K L : D Λ X} (a : ShiftedHom L K n) : (ofD a).hom = (derivedPullbackIdIso Λ X).hom.app L ≫ a :=
  SH.mk0_comp _ _ _
theorem comp_assoc (α : DerivedArrowOver e k J K) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {ef fg efg} {a b c : ℤ}
    (h₁ : e ≫ f = ef) (h₂ : f ≫ g = fg) (h₃ : ef ≫ g = efg) (k₁ : k + n = a) (k₂ : n + m = b) (k₃ : a + m = c) :
    (α.comp φ ef a).comp ψ efg c = α.comp (φ.comp ψ fg b) efg c (by rw [← h₂, ← h₃, ← h₁]; simp) := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, SH.comp_mid, SH.map_nat, SH.comp_left, SH.map_left,
    SH.comp_left, ShiftedHom.map_comp, ← ShiftedHom.comp_map, ShiftedHom.comp_assoc _ _ _ k₂ k₁ (by omega),
    ← Category.assoc, ← Category.assoc, derivedPullbackCompIso_assoc_inv_app e f g h₁ h₂ h₃]
theorem ofD_comp_hom (a : ShiftedHom K K' n) (φ : DerivedArrowOver f m K L) (h : n + m = k) :
    ((ofD a).comp φ f k).hom = φ.hom.comp a h := by
  rw [derivedArrowOver_comp_hom, ofD_hom, SH.comp_mid, SH.map_nat, SH.comp_left, ShiftedHom.id_map,
    ← derivedPullbackCompIso_id_left_app f (Category.id_comp f), Iso.inv_hom_id_app_assoc]
theorem comp_ofD_hom (φ : DerivedArrowOver f n K L) (b : ShiftedHom L' L m) (h : n + m = k) :
    (φ.comp (ofD b) f k).hom = (b.map (derivedEtalePullback Λ f)).comp φ.hom h := by
  rw [derivedArrowOver_comp_hom, ofD_hom, SH.map_left, SH.comp_left, ← derivedPullbackCompIso_id_right_app f (Category.comp_id f),
    Iso.inv_hom_id_app_assoc]
@[simp] theorem id_comp (φ : DerivedArrowOver f n K L) : (id K).comp φ f n = φ := by
  apply derivedArrowOver_ext
  rw [DerivedArrowOver.id, ofD₀, ofD_comp_hom _ _ (zero_add n)]
  exact ShiftedHom.comp_mk₀_id _ _ _
@[simp] theorem comp_id (φ : DerivedArrowOver f n K L) : φ.comp (id L) f n = φ := by
  apply derivedArrowOver_ext
  rw [DerivedArrowOver.id, ofD₀, comp_ofD_hom _ _ (add_zero n), ShiftedHom.map_mk₀, CategoryTheory.Functor.map_id]
  exact ShiftedHom.mk₀_id_comp _ _ _
theorem ofD_comp {K L M : D Λ X} (a : ShiftedHom L K n) (b : ShiftedHom M L m) (h : n + m = k) :
    (ofD a).comp (ofD b) (𝟙 X) k = ofD (b.comp a h) := by
  apply derivedArrowOver_ext
  rw [ofD_comp_hom _ _ h, ofD_hom, ofD_hom, SH.comp_left]
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem derivedArrowOver_add_hom (φ φ' : DerivedArrowOver f n K L) : (φ + φ').hom = φ.hom + φ'.hom := rfl
theorem derivedArrowOver_smul_hom (r : Λ) (φ : DerivedArrowOver f n K L) : (r • φ).hom = r • φ.hom := rfl
theorem derivedArrowOver_zero_hom : (0 : DerivedArrowOver f n K L).hom = 0 := rfl
@[simp] theorem add_comp (φ φ' : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    (φ + φ').comp ψ fg k h hk = φ.comp ψ fg k h hk + φ'.comp ψ fg k h hk := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_add_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_add_hom, ShiftedHom.comp_add, Preadditive.comp_add]
@[simp] theorem comp_add (φ : DerivedArrowOver f n K L) (ψ ψ' : DerivedArrowOver g m L M) {fg k} (h hk) :
    φ.comp (ψ + ψ') fg k h hk = φ.comp ψ fg k h hk + φ.comp ψ' fg k h hk := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_add_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_add_hom, ShiftedHom.map_add, ShiftedHom.add_comp,
    Preadditive.comp_add]
@[simp] theorem smul_comp (r : Λ) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    (r • φ).comp ψ fg k h hk = r • φ.comp ψ fg k h hk := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_smul_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_smul_hom, ShiftedHom.comp_smul, Linear.comp_smul]
@[simp] theorem comp_smul (r : Λ) (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) :
    φ.comp (r • ψ) fg k h hk = r • φ.comp ψ fg k h hk := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_smul_hom, derivedArrowOver_comp_hom, derivedArrowOver_comp_hom, derivedArrowOver_smul_hom, ShiftedHom.map_smul, ShiftedHom.smul_comp,
    Linear.comp_smul]
@[simp] theorem zero_comp (ψ : DerivedArrowOver g m L M) {fg k} (h hk) : (0 : DerivedArrowOver f n K L).comp ψ fg k h hk = 0 := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_comp_hom, derivedArrowOver_zero_hom, derivedArrowOver_zero_hom, ShiftedHom.comp_zero, Limits.comp_zero]
@[simp] theorem comp_zero (φ : DerivedArrowOver f n K L) {fg k} (h hk) : φ.comp (0 : DerivedArrowOver g m L M) fg k h hk = 0 := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_comp_hom, derivedArrowOver_zero_hom, derivedArrowOver_zero_hom, ShiftedHom.map_zero, ShiftedHom.zero_comp, Limits.comp_zero]
def ofDEquiv (K L : D Λ X) (n : ℤ) : ShiftedHom L K n ≃ₗ[Λ] DerivedArrowOver (𝟙 X) n K L :=
  LinearEquiv.ofBijective
    { toFun := ofD
      map_add' := fun a b => derivedArrowOver_ext (by rw [derivedArrowOver_add_hom, ofD_hom, ofD_hom, ofD_hom, Preadditive.comp_add])
      map_smul' := fun r a => derivedArrowOver_ext (by rw [RingHom.id_apply, derivedArrowOver_smul_hom, ofD_hom, ofD_hom, Linear.comp_smul]) }
    ⟨fun a b hab => by
      have := congrArg hom hab
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ofD_hom] at this
      exact (cancel_epi _).1 this,
     fun φ => ⟨(derivedPullbackIdIso Λ X).inv.app L ≫ φ.hom, derivedArrowOver_ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ofD_hom, Iso.hom_inv_id_app_assoc])⟩⟩
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem cart_isCartesianOfDegree (f : X ⟶ Y) (L : D Λ Y) : (cartesianArrow f L).IsCartesianOfDegree :=
  (SH.isIso_mk0_iff (𝟙 ((derivedEtalePullback Λ f).obj L))).2 inferInstance
theorem ofD_degreeZero_hom {K L : D Λ X} (a : L ⟶ K) :
    (ofD₀ a).hom = ShiftedHom.mk₀ (0:ℤ) rfl ((derivedPullbackIdIso Λ X).hom.app L ≫ a) := by
  rw [ofD₀, ofD_hom, SH.left_mk0]
theorem ofD₀_isCartesianOfDegree {K L : D Λ X} (a : L ⟶ K) : (ofD₀ a).IsCartesianOfDegree ↔ IsIso a := by
  unfold IsCartesianOfDegree
  rw [ofD_degreeZero_hom, SH.isIso_mk0_iff]
  exact ⟨fun _ => IsIso.of_isIso_comp_left ((derivedPullbackIdIso Λ X).hom.app L) a, fun _ => inferInstance⟩
theorem id_isCartesianOfDegree (K : D Λ X) : (id K).IsCartesianOfDegree := (ofD₀_isCartesianOfDegree (𝟙 K)).2 inferInstance
theorem IsCartesianOfDegree.bij {φ : DerivedArrowOver f n K L} (hφ : φ.IsCartesianOfDegree) (e : W ⟶ X) (ef : W ⟶ Y) (h : e ≫ f = ef) (m k : ℤ)
    (hk : m + n = k) (J : D Λ W) : Function.Bijective fun α : DerivedArrowOver e m J K => α.comp φ ef k := by
  have : IsIso (φ.hom.map (derivedEtalePullback Λ e) : _ ⟶ _) := SH.isIso_map _ _ hφ
  have hb := SH.bij (Z := J) (φ.hom.map (derivedEtalePullback Λ e)) hk
  have h2 : Function.Bijective (fun y : ShiftedHom ((derivedEtalePullback Λ e).obj ((derivedEtalePullback Λ f).obj L)) J k =>
      ((derivedPullbackCompIso Λ e f ef h).inv.app L ≫ y : ShiftedHom ((derivedEtalePullback Λ ef).obj L) J k)) :=
    ⟨fun a b hab => (cancel_epi _).1 hab, fun y => ⟨(derivedPullbackCompIso Λ e f ef h).hom.app L ≫ y, by
      simp only [Iso.inv_hom_id_app_assoc]⟩⟩
  have e1 : (fun α : DerivedArrowOver e m J K => α.comp φ ef k) = fun α =>
      ((fun y => ((derivedPullbackCompIso Λ e f ef h).inv.app L ≫ y : ShiftedHom ((derivedEtalePullback Λ ef).obj L) J k)) ∘
        (fun y => (φ.hom.map (derivedEtalePullback Λ e)).comp y hk)) α := funext fun α => derivedArrowOver_comp_hom α φ ef k h hk
  rw [e1]
  exact h2.comp hb
theorem isCartesianOfDegree_of_bij (φ : DerivedArrowOver f n K L) (H : ∀ (m k : ℤ) (hk : m + n = k) (J : D Λ X),
    Function.Bijective fun α : DerivedArrowOver (𝟙 X) m J K => α.comp φ f k) : φ.IsCartesianOfDegree := by
  unfold IsCartesianOfDegree
  apply SH.isIso_of_bij
  intro J
  have h1 := (H 0 n (zero_add n) J).comp ((ofDEquiv J K 0).bijective.comp (ShiftedHom.homEquiv (0:ℤ) rfl).bijective)
  have key : ∀ z : K ⟶ J, (φ.hom : _ ⟶ _) ≫ z⟦n⟧' = ((ofD (ShiftedHom.mk₀ (0:ℤ) rfl z)).comp φ f n).hom :=
    fun z => by rw [ofD_comp_hom _ _ (zero_add n)]; exact (ShiftedHom.comp_mk₀ _ _ _ _).symm
  have e1 : (fun z : K ⟶ J => (φ.hom : _ ⟶ _) ≫ z⟦n⟧') = fun z =>
      ((fun α : DerivedArrowOver (𝟙 X) 0 J K => α.comp φ f n) ∘ ofDEquiv J K 0 ∘ ShiftedHom.homEquiv (0:ℤ) rfl) z :=
    funext fun z => key z
  rw [e1]
  exact h1
theorem IsCartesianOfDegree.comp {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} (h₁ : φ.IsCartesianOfDegree) (h₂ : ψ.IsCartesianOfDegree) {fg k} (h hk) :
    (φ.comp ψ fg k h hk).IsCartesianOfDegree := by
  unfold IsCartesianOfDegree
  rw [derivedArrowOver_comp_hom]
  have := SH.isIso_comp _ _ hk (SH.isIso_map _ (derivedEtalePullback Λ f) h₂) h₁
  infer_instance
theorem IsCartesianOfDegree.of_comp {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {fg k} (h hk) (h₁ : (φ.comp ψ fg k h hk).IsCartesianOfDegree)
    (h₂ : ψ.IsCartesianOfDegree) : φ.IsCartesianOfDegree := by
  unfold IsCartesianOfDegree at h₁ ⊢
  rw [derivedArrowOver_comp_hom] at h₁
  have := IsIso.of_isIso_comp_left ((derivedPullbackCompIso Λ f g fg h).inv.app M) ((ψ.hom.map (derivedEtalePullback Λ f)).comp φ.hom hk)
  exact SH.isIso_of_comp _ _ hk (SH.isIso_map _ (derivedEtalePullback Λ f) h₂) this
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
section sheaves
variable {F F' : Sh Λ X} {G : Sh Λ Y} {H : Sh Λ Z}
theorem ofSh_hom (a : (pb Λ f).obj G ⟶ F) : (ofSh a).hom = ShiftedHom.mk₀ (0:ℤ) rfl
    (((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app G ≫ (singleTerm₂ Λ X).map a) := rfl
theorem ofSh_bij : Function.Bijective (ofSh : ((pb Λ f).obj G ⟶ F) → _) := by
  have e1 : (ofSh : ((pb Λ f).obj G ⟶ F) → DerivedArrowOver f 0 _ _) = fun a => ((ShiftedHom.homEquiv (0:ℤ) rfl) ∘
      (fun x => ((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app G ≫ x) ∘ (singleTerm₂ Λ X).map) a := rfl
  rw [e1]
  refine (ShiftedHom.homEquiv (0:ℤ) rfl).bijective.comp (Function.Bijective.comp ?_ ?_)
  · exact ⟨fun x y hxy => (cancel_epi _).1 hxy, fun y =>
      ⟨((pb Λ f).mapDerivedCategorySingleFunctor 0).inv.app G ≫ y, by simp⟩⟩
  · exact ⟨(singleTerm₂ Λ X).map_injective, (singleTerm₂ Λ X).map_surjective⟩
theorem ofSh_add (a b : (pb Λ f).obj G ⟶ F) : ofSh (a + b) = ofSh a + ofSh b := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_add_hom, ofSh_hom, ofSh_hom, ofSh_hom, Functor.map_add, Preadditive.comp_add, ShiftedHom.mk₀_add]
theorem ofSh_smul (r : Λ) (a : (pb Λ f).obj G ⟶ F) : ofSh (r • a) = r • ofSh a := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_smul_hom, ofSh_hom, ofSh_hom, Functor.map_smul, Linear.comp_smul, ShiftedHom.mk₀_smul]
theorem ofSh_comp (a : (pb Λ f).obj G ⟶ F) (b : (pb Λ g).obj H ⟶ G) {fg} (h : f ≫ g = fg) :
    (ofSh a).comp (ofSh b) fg 0 = ofSh ((pbComp Λ f g fg h).inv.app H ≫ (pb Λ f).map b ≫ a) := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_comp_hom, ofSh_hom, ofSh_hom, ofSh_hom, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, SH.left_mk0]
  congr 1
  have h1 := dC_app_singleFunctor (pbComp Λ f g fg h).hom H
  rw [← derivedPullbackCompIso_hom] at h1
  have h2 := ((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.naturality b
  simp only [Functor.comp_map] at h2
  rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% h2,
    ← cancel_epi ((derivedPullbackCompIso Λ f g fg h).hom.app ((singleTerm₂ Λ Z).obj H)), Iso.hom_inv_id_app_assoc, reassoc_of% h1,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp_assoc,
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
theorem ofD_degreeZero_single_map (a : F ⟶ F') : ofD₀ ((singleTerm₂ Λ X).map a) = ofSh ((etalePullbackIdIso Λ X).hom.app F ≫ a) := by
  apply derivedArrowOver_ext
  rw [ofD_degreeZero_hom, ofSh_hom, derivedPullbackIdIso_hom, dNatId_single, CategoryTheory.Functor.map_comp, Category.assoc]
theorem ofSh_isCartesianOfDegree (a : (pb Λ f).obj G ⟶ F) : (ofSh a).IsCartesianOfDegree ↔ IsIso a := by
  unfold IsCartesianOfDegree
  rw [ofSh_hom, SH.isIso_mk0_iff]
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  have := IsIso.of_isIso_comp_left (((pb Λ f).mapDerivedCategorySingleFunctor 0).hom.app G) ((singleTerm₂ Λ X).map a)
  exact isIso_of_reflects_iso a (singleTerm₂ Λ X)
theorem cst_comp (N : ModuleCat.{0} Λ) {fg} (h : f ≫ g = fg) : (cst f N).comp (cst g N) fg 0 = cst fg N := by
  rw [DerivedArrowOver.cst, DerivedArrowOver.cst, DerivedArrowOver.cst, ofSh_comp _ _ h]
  congr 1
  rw [constantSheafPullbackIso_comp_app Λ f g fg h N, Iso.inv_hom_id_app_assoc]
theorem cst_id (N : ModuleCat.{0} Λ) : cst (𝟙 X) N = id _ := by
  apply derivedArrowOver_ext
  rw [DerivedArrowOver.cst, ofSh_hom, DerivedArrowOver.id, ofD_degreeZero_hom, derivedPullbackIdIso_hom, dNatId_single]
  have := congr_app (constantSheafPullbackIso_id Λ X) N
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Category.comp_id] at this
  rw [this, Category.assoc]
  simp
theorem cst_isCartesianOfDegree (N : ModuleCat.{0} Λ) : (cst f N).IsCartesianOfDegree := (ofSh_isCartesianOfDegree _).2 inferInstance
theorem cst_nat {N N' : ModuleCat.{0} Λ} (a : N ⟶ N') :
    (cst f N').comp (ofD₀ ((singleTerm₂ Λ Y).map ((EtaleCohomologyTheory.cst Λ Y).map a))) f 0 =
      (ofD₀ ((singleTerm₂ Λ X).map ((EtaleCohomologyTheory.cst Λ X).map a))).comp (cst f N) f 0 := by
  rw [ofD_degreeZero_single_map, ofD_degreeZero_single_map, DerivedArrowOver.cst, DerivedArrowOver.cst, ofSh_comp _ _ (Category.comp_id f), ofSh_comp _ _ (Category.id_comp f)]
  congr 1
  have r1 := congr_app (pbComp_id_right Λ f (Category.comp_id f)) ((EtaleCohomologyTheory.cst Λ Y).obj N)
  have r2 := congr_app (pbComp_id_left Λ f (Category.id_comp f)) ((EtaleCohomologyTheory.cst Λ Y).obj N)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_hom_app, Category.comp_id] at r1 r2
  have n1 := (constantSheafPullbackIso Λ f).hom.naturality a
  have n2 := (etalePullbackIdIso Λ X).hom.naturality ((constantSheafPullbackIso Λ f).hom.app N)
  simp only [Functor.comp_map, Functor.id_map] at n1 n2
  have r1' : (pbComp Λ f (𝟙 Y) f (Category.comp_id f)).hom.app ((EtaleCohomologyTheory.cst Λ Y).obj N) =
      (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app ((EtaleCohomologyTheory.cst Λ Y).obj N)) := r1.trans (Category.comp_id _)
  have r2' : (pbComp Λ (𝟙 X) f f (Category.id_comp f)).hom.app ((EtaleCohomologyTheory.cst Λ Y).obj N) =
      (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj ((EtaleCohomologyTheory.cst Λ Y).obj N)) := r2.trans (Category.comp_id _)
  rw [CategoryTheory.Functor.map_comp, Category.assoc, n1, ← r1', Iso.inv_hom_id_app_assoc, reassoc_of% n2]
  erw [← r2', Iso.inv_hom_id_app_assoc]
end sheaves
theorem tr_isCartesianOfDegree (K : D Λ X) {T T' : SmallScheme₂} (b : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (h) : (tr K b a a' h).IsCartesianOfDegree :=
  (SH.isIso_mk0_iff _).2 inferInstance
theorem tr_comp_cart_eq_cart (K : D Λ X) {T T' : SmallScheme₂} (b : T' ⟶ T) (a : T ⟶ X) (a' : T' ⟶ X) (h) :
    (tr K b a a' h).comp (cartesianArrow a K) a' 0 = cartesianArrow a' K := by
  apply derivedArrowOver_ext
  rw [derivedArrowOver_comp_hom]
  show _ ≫ ((ShiftedHom.mk₀ (0:ℤ) rfl (𝟙 _)).map (derivedEtalePullback Λ b)).comp (ShiftedHom.mk₀ (0:ℤ) rfl _) _ = _
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, SH.left_mk0, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app]
  rfl
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
def Univ {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D} (φ : F.obj L ⟶ K) : Prop :=
  ∀ M : C, Function.Bijective fun b : M ⟶ L => F.map b ≫ φ
section univ
variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {L : C} {K : D}
theorem univ_at_iso {φ : F.obj L ⟶ K} {M M' : C} (e : M' ≅ M)
    (h : Function.Bijective fun b : M' ⟶ L => F.map b ≫ φ) :
    Function.Bijective fun b : M ⟶ L => F.map b ≫ φ := by
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩
  · dsimp only at hb
    have : e.hom ≫ b₁ = e.hom ≫ b₂ := h.1 (by
      dsimp only; simp only [Functor.map_comp, Category.assoc]; rw [hb])
    simpa using this
  · obtain ⟨b, hb⟩ := h.2 (F.map e.hom ≫ y)
    dsimp only at hb ⊢
    refine ⟨e.inv ≫ b, ?_⟩
    simp only [Functor.map_comp, Category.assoc]
    rw [hb, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.id_comp]
theorem univ_comp_iso {φ : F.obj L ⟶ K} (h : Univ F φ) {K' : D} (e : K ≅ K') : Univ F (φ ≫ e.hom) := by
  intro M
  have := (h M)
  refine ⟨fun b₁ b₂ hb => this.1 ?_, fun y => ?_⟩
  · dsimp only at hb ⊢
    simpa [← Category.assoc] using hb
  · obtain ⟨b, hb⟩ := this.2 (y ≫ e.inv)
    dsimp only at hb ⊢
    refine ⟨b, ?_⟩
    rw [← Category.assoc, hb]; simp
theorem univ_iso_comp {L' : C} (e : L' ≅ L) {φ : F.obj L ⟶ K} (h : Univ F φ) : Univ F (F.map e.hom ≫ φ) := by
  intro M
  refine ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩
  · dsimp only at hb
    have : b₁ ≫ e.hom = b₂ ≫ e.hom := (h M).1 (by
      dsimp only; simp only [Functor.map_comp, Category.assoc]; exact hb)
    simpa using this
  · obtain ⟨b, hb⟩ := (h M).2 y
    dsimp only at hb ⊢
    refine ⟨b ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← F.map_comp, Category.assoc, e.inv_hom_id, Category.comp_id]; exact hb
theorem univ_of_essSurj {C₀ : Type*} [Category* C₀] (Q : C₀ ⥤ C) [Q.EssSurj] {φ : F.obj L ⟶ K}
    (h : ∀ M₀, Function.Bijective fun b : Q.obj M₀ ⟶ L => F.map b ≫ φ) : Univ F φ :=
  fun M => univ_at_iso F (Q.objObjPreimageIso M) (h _)
end univ
section shift
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
  {L : C} {K : D}
theorem univ_shift {φ : F.obj L ⟶ K} (h : Univ F φ) (m : ℤ) :
    Univ F ((F.commShiftIso m).hom.app L ≫ φ⟦m⟧') := by
  intro M
  refine univ_at_iso F ((shiftFunctorCompIsoId C (-m) m (by omega)).app M) ?_
  set M' := M⟦-m⟧
  have hs : Function.Bijective fun b' : M' ⟶ L => b'⟦m⟧' :=
    ((shiftEquiv C m).fullyFaithfulFunctor).map_bijective M' L
  rw [← Function.Bijective.of_comp_iff _ hs]
  have e : ((fun b : (M'⟦m⟧ : C) ⟶ L⟦m⟧ => F.map b ≫ (F.commShiftIso m).hom.app L ≫ φ⟦m⟧') ∘
      fun b' : M' ⟶ L => b'⟦m⟧') = (fun y => (F.commShiftIso m).hom.app M' ≫ y) ∘
      (fun z : F.obj M' ⟶ K => z⟦m⟧') ∘ (fun b' : M' ⟶ L => F.map b' ≫ φ) := by
    funext b'
    simp only [Function.comp_apply, Functor.map_comp]
    rw [← Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc]
  refine e ▸ Function.Bijective.comp ?_ (Function.Bijective.comp ?_ (h M'))
  · exact ⟨fun a b hab => (cancel_epi _).1 hab, fun y => ⟨(F.commShiftIso m).inv.app M' ≫ y, by simp⟩⟩
  · exact ((shiftEquiv D m).fullyFaithfulFunctor).map_bijective _ _
end shift
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
variable {C D : Type*} [Category* C] [Category* D]
theorem univ_unique (F : C ⥤ D) {L L' : C} {K : D} {φ : F.obj L ⟶ K} {φ' : F.obj L' ⟶ K} (h : Univ F φ)
    (h' : Univ F φ') : Nonempty (L ≅ L') := by
  obtain ⟨b, hb⟩ := (h' L).2 φ
  obtain ⟨b', hb'⟩ := (h L').2 φ'
  dsimp only at hb hb'
  refine ⟨⟨b, b', (h L).1 ?_, (h' L').1 ?_⟩⟩
  · dsimp only; rw [Functor.map_comp, Category.assoc, hb', hb, F.map_id, Category.id_comp]
  · dsimp only; rw [Functor.map_comp, Category.assoc, hb, hb', F.map_id, Category.id_comp]
theorem univ_iff_isIso (e : C ≌ D) {L : C} {K : D} (φ : e.functor.obj L ⟶ K) : Univ e.functor φ ↔ IsIso φ := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (h (e.inverse.obj K)).2 (e.counitIso.hom.app K)
    dsimp only at hb
    refine ⟨⟨e.counitIso.inv.app K ≫ e.functor.map b, ?_, by rw [Category.assoc, hb, Iso.inv_hom_id_app]; rfl⟩⟩
    have hx : e.functor.map (e.fullyFaithfulFunctor.preimage (φ ≫ e.counitIso.inv.app K ≫ e.functor.map b)) ≫ φ =
        e.functor.map (𝟙 L) ≫ φ := by
      rw [Functor.FullyFaithful.map_preimage, Category.assoc, Category.assoc, hb, Iso.inv_hom_id_app,
        e.functor.map_id, Category.id_comp]; exact Category.comp_id _
    have := (h L).1 hx
    rw [← e.fullyFaithfulFunctor.map_preimage (φ ≫ e.counitIso.inv.app K ≫ e.functor.map b), this, e.functor.map_id]
  · intro _ M
    refine Function.Bijective.comp ⟨fun x y hxy => (cancel_mono φ).1 hxy, fun y => ⟨y ≫ inv φ, by simp⟩⟩
      (e.fullyFaithfulFunctor.map_bijective M L)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
section cx
variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] {F : B ⥤ A} {G : A ⥤ B}
  (adj : F ⊣ G) [F.Additive] [G.Additive]
def complexUnitApp {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex B c) :
    K ⟶ (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K) where
  f i := adj.unit.app (K.X i)
  comm' i j _ := (adj.unit.naturality (K.d i j)).symm
def complexCounitApp {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (F.mapHomologicalComplex c).obj ((G.mapHomologicalComplex c).obj K) ⟶ K where
  f i := adj.counit.app (K.X i)
  comm' i j _ := (adj.counit.naturality (K.d i j)).symm
def complexAdjunction {ι : Type*} (c : ComplexShape ι) : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
  { unit := { app := fun K => complexUnitApp adj K
              naturality := fun K L g => by ext i; exact adj.unit.naturality (g.f i) }
    counit := { app := fun K => complexCounitApp adj K
                naturality := fun K L g => by ext i; exact adj.counit.naturality (g.f i) }
    left_triangle := by
      ext K i; dsimp [complexUnitApp, complexCounitApp]; erw [Category.id_comp]; exact adj.left_triangle_components (K.X i)
    right_triangle := by
      ext K i; dsimp [complexUnitApp, complexCounitApp]; erw [Category.id_comp]; exact adj.right_triangle_components (K.X i) }
end cx
section ki
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
theorem exists_Q_map_eq_of_isKInjective {X L : CochainComplex C ℤ} [L.IsKInjective] (y : Q.obj X ⟶ Q.obj L) :
    ∃ g : X ⟶ L, Q.map g = y := by
  obtain ⟨z, hz⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj X) L).2
      ((quotientCompQhIso C).hom.app X ≫ y ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective z
  refine ⟨g, ?_⟩
  rw [← cancel_epi ((quotientCompQhIso C).hom.app X), ← quotientCompQhIso_hom_naturality, hz]
  simp
theorem homotopy_of_Q_map_eq_of_isKInjective {X L : CochainComplex C ℤ} [L.IsKInjective] {g₁ g₂ : X ⟶ L} (h : Q.map g₁ = Q.map g₂) :
    Nonempty (Homotopy g₁ g₂) := by
  have h' : Qh.map ((HomotopyCategory.quotient C _).map g₁) = Qh.map ((HomotopyCategory.quotient C _).map g₂) := by
    rw [← cancel_mono ((quotientCompQhIso C).hom.app L), quotientCompQhIso_hom_naturality,
      quotientCompQhIso_hom_naturality, h]
  exact ⟨HomotopyCategory.homotopyOfEq _ _ ((CochainComplex.IsKInjective.Qh_map_bijective _ L).1 h')⟩
end ki
section der
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
def derivedCounit (I : CochainComplex A ℤ) :
    F.mapDerivedCategory.obj (Q.obj ((G.mapHomologicalComplex _).obj I)) ⟶ Q.obj I :=
  F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map ((complexAdjunction adj _).counit.app I)
theorem derivedCounit_fac {M₀ : CochainComplex B ℤ} (I : CochainComplex A ℤ) (g : M₀ ⟶ (G.mapHomologicalComplex _).obj I) :
    F.mapDerivedCategory.map (Q.map g) ≫ derivedCounit adj I =
      F.mapDerivedCategoryFactors.hom.app M₀ ≫ Q.map (((complexAdjunction adj _).homEquiv _ _).symm g) := by
  rw [derivedCounit, Adjunction.homEquiv_counit, ← Category.assoc, Functor.mapDerivedCategoryFactors_hom_naturality,
    Category.assoc, Q.map_comp]
theorem univ_derivedCounit (I : CochainComplex A ℤ) [I.IsKInjective]
    [CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)] :
    Univ F.mapDerivedCategory (derivedCounit adj I) := by
  refine univ_of_essSurj _ Q (fun M₀ => ⟨fun b₁ b₂ hb => ?_, fun y => ?_⟩)
  · obtain ⟨g₁, rfl⟩ := exists_Q_map_eq_of_isKInjective b₁
    obtain ⟨g₂, rfl⟩ := exists_Q_map_eq_of_isKInjective b₂
    dsimp only at hb
    rw [derivedCounit_fac, derivedCounit_fac, cancel_epi] at hb
    obtain ⟨H⟩ := homotopy_of_Q_map_eq_of_isKInjective hb
    have k₁ := (Adjunction.homEquiv_unit (complexAdjunction adj (ComplexShape.up ℤ)) _ _ (((complexAdjunction adj _).homEquiv _ _).symm g₁))
    have k₂ := (Adjunction.homEquiv_unit (complexAdjunction adj (ComplexShape.up ℤ)) _ _ (((complexAdjunction adj _).homEquiv _ _).symm g₂))
    rw [Equiv.apply_symm_apply] at k₁ k₂
    rw [k₁, k₂]
    exact Q_map_eq_of_homotopy (h := (G.mapHomotopy H).compLeft _)
  · obtain ⟨c, hc⟩ := exists_Q_map_eq_of_isKInjective (F.mapDerivedCategoryFactors.inv.app M₀ ≫ y)
    refine ⟨Q.map ((complexAdjunction adj _).homEquiv _ _ c), ?_⟩
    dsimp only
    rw [derivedCounit_fac, Equiv.symm_apply_apply, hc]
    simp
include adj in
theorem abs_exists_push [EnoughInjectives A] (K : DerivedCategory A) (a : ℤ) [K.IsGE a] :
    ∃ (L : DerivedCategory B) (φ : F.mapDerivedCategory.obj L ⟶ K), L.IsGE a ∧ Univ F.mapDerivedCategory φ := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K a
  obtain ⟨I, i, _, hI, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K₀ a
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I a
  have hJ : ∀ n, Injective (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X n) :=
    fun n => Adjunction.map_injective adj (I.X n) (hI n)
  have : CochainComplex.IsStrictlyGE ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro j hj
    exact G.map_isZero (CochainComplex.isZero_of_isStrictlyGE I a j hj)
  have : CochainComplex.IsKInjective ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    CochainComplex.isKInjective_of_injective _ a
  refine ⟨Q.obj ((G.mapHomologicalComplex _).obj I), derivedCounit adj I ≫ ((asIso (Q.map i)).symm ≪≫ e.symm).hom,
    inferInstance, univ_comp_iso _ (univ_derivedCounit adj I) _⟩
end der
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
section t
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
theorem mapDerivedCategory_isGE (K : DerivedCategory B) (n : ℤ) [K.IsGE n] : (F.mapDerivedCategory.obj K).IsGE n := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE K n
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro j hj
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyGE K₀ n j hj)
  have : (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀)).IsGE n := inferInstance
  exact TStructure.t.isGE_of_iso (((F.mapDerivedCategoryFactors.app K₀).symm ≪≫ F.mapDerivedCategory.mapIso e.symm :
    Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) ≅ _)) n
theorem mapDerivedCategory_isLE (K : DerivedCategory B) (n : ℤ) [K.IsLE n] : (F.mapDerivedCategory.obj K).IsLE n := by
  obtain ⟨K₀, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE K n
  have : CochainComplex.IsStrictlyLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) n := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro j hj
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyLE K₀ n j hj)
  have : (Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀)).IsLE n := inferInstance
  exact TStructure.t.isLE_of_iso (((F.mapDerivedCategoryFactors.app K₀).symm ≪≫ F.mapDerivedCategory.mapIso e.symm :
    Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀) ≅ _)) n
end t
section dadj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
def dAdj : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  letI : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  (complexAdjunction adj (ComplexShape.up ℤ)).localization Q (HomologicalComplex.quasiIso B _) Q
    (HomologicalComplex.quasiIso A _) _ _
theorem dAdj_counit_app (X : CochainComplex A ℤ) :
    (dAdj adj).counit.app (Q.obj X) = F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app X) ≫
      F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex _).obj X) ≫
        Q.map ((complexAdjunction adj (ComplexShape.up ℤ)).counit.app X) := by
  let : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ)) Q Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_counit_app (complexAdjunction adj (ComplexShape.up ℤ)) Q (HomologicalComplex.quasiIso B _) Q
    (HomologicalComplex.quasiIso A _) _ _ X
theorem univ_dAdj_counit (Y : DerivedCategory A) : Univ F.mapDerivedCategory ((dAdj adj).counit.app Y) := by
  intro M
  have e : (fun b : M ⟶ G.mapDerivedCategory.obj Y => F.mapDerivedCategory.map b ≫ (dAdj adj).counit.app Y) =
      ((dAdj adj).homEquiv M Y).symm := by
    funext b; rw [Adjunction.homEquiv_counit]
  rw [e]; exact Equiv.bijective _
def dAdjEquiv (X : DerivedCategory B) (Y : DerivedCategory A) (n : ℤ) :
    ShiftedHom (F.mapDerivedCategory.obj X) Y n ≃ ShiftedHom X (G.mapDerivedCategory.obj Y) n :=
  (Equiv.ofBijective (fun a : ShiftedHom X (G.mapDerivedCategory.obj Y) n =>
    (a.map F.mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ((dAdj adj).counit.app Y)) (zero_add n)) (by
      have := univ_shift _ (univ_dAdj_counit adj Y) n X
      convert this using 1
      funext a
      rw [ShiftedHom.comp_mk₀, ShiftedHom.map, Category.assoc])).symm
theorem dAdjEquiv_symm_apply (X : DerivedCategory B) (Y : DerivedCategory A) (n : ℤ)
    (a : ShiftedHom X (G.mapDerivedCategory.obj Y) n) :
    (dAdjEquiv adj X Y n).symm a =
      (a.map F.mapDerivedCategory).comp (ShiftedHom.mk₀ 0 rfl ((dAdj adj).counit.app Y)) (zero_add n) := rfl
end dadj
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits DerivedCategory
noncomputable section
namespace EtaleCohomologyTheory
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {F : B ⥤ A} {G : A ⥤ B} (adj : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] [HasDerivedCategory B] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
theorem single_counit_complexAdjunction (F0 : A) :
    (F.mapCochainComplexSingleFunctor 0).hom.app (G.obj F0) ≫
        (CochainComplex.singleFunctor A 0).map (adj.counit.app F0) =
      (F.mapHomologicalComplex _).map ((G.mapCochainComplexSingleFunctor 0).inv.app F0) ≫
        (complexAdjunction adj (ComplexShape.up ℤ)).counit.app ((CochainComplex.singleFunctor A 0).obj F0) := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simp [Functor.mapCochainComplexSingleFunctor, complexAdjunction, complexCounitApp]
    erw [HomologicalComplex.single_map_f_self]
    simp
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _
theorem single_counit_eq (F0 : A) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj F0) ≫ (singleFunctor A 0).map (adj.counit.app F0) =
      F.mapDerivedCategory.map (Q.map ((G.mapCochainComplexSingleFunctor 0).inv.app F0)) ≫
        derivedCounit adj ((CochainComplex.singleFunctor A 0).obj F0) := by
  rw [derivedCounit, ← Category.assoc]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality]
  rw [Category.assoc, ← Q.map_comp, ← single_counit_complexAdjunction, Q.map_comp, ← Category.assoc]
  congr 1
  rw [← Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
  erw [Iso.hom_inv_id_app_assoc]
theorem univ_single_counit (F0 : A) :
    Univ F.mapDerivedCategory
      ((F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj F0) ≫ (singleFunctor A 0).map (adj.counit.app F0)) := by
  rw [single_counit_eq]
  set X := (CochainComplex.singleFunctor A 0).obj F0
  have e : derivedCounit adj X = F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.inv.app X) ≫
      (dAdj adj).counit.app (Q.obj X) := by
    rw [dAdj_counit_app, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl
  rw [e, ← Category.assoc, ← Functor.map_comp]
  exact univ_iso_comp _ (asIso (Q.map ((G.mapCochainComplexSingleFunctor 0).inv.app F0)) ≪≫
    (G.mapDerivedCategoryFactors.app X).symm) (univ_dAdj_counit adj _)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem ofD_bijective (K L : D Λ X) (n : ℤ) : Function.Bijective (ofD : ShiftedHom L K n → DerivedArrowOver (𝟙 X) n K L) :=
  (ofDEquiv K L n).bijective
theorem isPush_iff_univ (φ : DerivedArrowOver f n K L) : φ.IsPush ↔ Univ (derivedEtalePullback Λ f) φ.hom := by
  constructor
  · intro h M
    have hb := h 0 n (add_zero n) M
    have e : (fun b : M ⟶ L => (derivedEtalePullback Λ f).map b ≫ φ.hom) =
        (fun ψ : DerivedArrowOver (𝟙 Y) 0 L M => φ.comp ψ f n) ∘ (fun b : M ⟶ L => ofD (ShiftedHom.mk₀ 0 rfl b)) := by
      funext b
      simp only [Function.comp_apply]
      have := comp_ofD_hom φ (ShiftedHom.mk₀ 0 rfl b) (add_zero n)
      rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at this
      exact this.symm
    rw [e]
    exact hb.comp ((ofD_bijective L M 0).comp (ShiftedHom.homEquiv 0 rfl).bijective)
  · intro h m k hk M
    have hu := univ_comp_iso _ (univ_shift _ h m) ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K) M
    rw [← Function.Bijective.of_comp_iff _ (ofD_bijective L M m)]
    have e2 : ((fun ψ : DerivedArrowOver (𝟙 Y) m L M => φ.comp ψ f k) ∘ ofD) = (fun b : ShiftedHom M L m =>
        (derivedEtalePullback Λ f).map b ≫ (((derivedEtalePullback Λ f).commShiftIso m).hom.app L ≫ φ.hom⟦m⟧') ≫
          ((shiftFunctorAdd' (D Λ X) n m k hk).symm.app K).hom) := by
      funext b
      simp only [Function.comp_apply]
      refine (comp_ofD_hom φ b hk).trans ?_
      simp only [ShiftedHom.comp, ShiftedHom.map, Category.assoc, Iso.app_hom, Iso.symm_hom]
    rw [e2]; exact hu
theorem exists_push (f : X ⟶ Y) (K : D Λ X) (a : ℤ) [K.IsGE a] :
    ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), L.IsGE a ∧ φ.IsPush := by
  obtain ⟨L, φ₀, hL, hu⟩ := abs_exists_push (etalePullbackPushAdj Λ f) K a
  refine ⟨L, DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl φ₀), hL, (isPush_iff_univ _).2 ?_⟩
  exact univ_comp_iso _ hu ((shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).symm.app K)
theorem counit_isPush [PreservesFiniteColimits (push Λ f)] (F : Sh Λ X) :
    (ofSh ((etalePullbackPushAdj Λ f).counit.app F)).IsPush := by
  rw [isPush_iff_univ]
  exact univ_comp_iso _ (univ_single_counit (etalePullbackPushAdj Λ f) F) ((shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).symm.app _)
theorem dCounit_isPush [PreservesFiniteColimits (push Λ f)] (K : D Λ X) :
    (DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl ((dAdj (etalePullbackPushAdj Λ f)).counit.app K)) :
      DerivedArrowOver f 0 K ((push Λ f).mapDerivedCategory.obj K)).IsPush := by
  rw [isPush_iff_univ]
  exact univ_comp_iso _ (univ_dAdj_counit (etalePullbackPushAdj Λ f) K) ((shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).symm.app _)
def derivedPullbackEquiv (f : X ⟶ Y) [IsIso f] : D Λ Y ≌ D Λ X :=
  CategoryTheory.Equivalence.mk (derivedEtalePullback Λ f) (derivedEtalePullback Λ (inv f)) (derivedPullbackCompIso Λ (inv f) f (𝟙 Y) (by simp) ≪≫ derivedPullbackIdIso Λ Y).symm
    (derivedPullbackCompIso Λ f (inv f) (𝟙 X) (by simp) ≪≫ derivedPullbackIdIso Λ X)
theorem isPush_iff_isCartesianOfDegree [IsIso f] (φ : DerivedArrowOver f n K L) : φ.IsPush ↔ φ.IsCartesianOfDegree := by
  rw [isPush_iff_univ]
  exact univ_iff_isIso (derivedPullbackEquiv f) φ.hom
theorem IsPush.bdd {φ : DerivedArrowOver f n K L} (h : φ.IsPush) (hK : Bdd K) : Bdd L := by
  obtain ⟨a, ha⟩ := hK
  have : (K⟦n⟧).IsGE (a - n) := DerivedCategory.TStructure.t.isGE_shift K a n (a - n) (by omega)
  obtain ⟨L', φ', hL', hu⟩ := abs_exists_push (etalePullbackPushAdj Λ f) (K⟦n⟧) (a - n)
  obtain ⟨e⟩ := univ_unique _ ((isPush_iff_univ φ).1 h) hu
  exact ⟨a - n, DerivedCategory.TStructure.t.isGE_of_iso e.symm _⟩
theorem IsCartesianOfDegree.bdd {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) (hL : Bdd L) : Bdd K := by
  obtain ⟨a, ha⟩ := hL
  have : ((derivedEtalePullback Λ f).obj L).IsGE a := mapDerivedCategory_isGE (pb Λ f) L a
  have : IsIso φ.hom := h
  have h2 : (K⟦n⟧).IsGE a := DerivedCategory.TStructure.t.isGE_of_iso (asIso φ.hom) a
  exact ⟨n + a, (DerivedCategory.TStructure.t.isGE_shift_iff K (n + a) n a (by omega)).1 h2⟩
theorem eq_zero_of_le (φ : DerivedArrowOver f n K L) (a b : ℤ) [K.IsGE a] [L.IsLE b] (h : n + b < a) : φ = 0 := by
  have : ((derivedEtalePullback Λ f).obj L).IsLE b := mapDerivedCategory_isLE (pb Λ f) L b
  have : (K⟦n⟧).IsGE (a - n) := DerivedCategory.TStructure.t.isGE_shift K a n (a - n) (by omega)
  exact DerivedCategory.TStructure.t.zero φ.hom b (a - n) (by omega)
end DerivedArrowOver
theorem bounded_single₂ (F : Sh Λ X) : Bdd ((singleTerm₂ Λ X).obj F) := ⟨0, inferInstance⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
namespace DerivedArrowOver
variable {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {J : D Λ W} {K K' : D Λ X} {L L' : D Λ Y} {M : D Λ Z}
theorem IsPush.bij {φ : DerivedArrowOver f n K L} (hφ : φ.IsPush) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (m k : ℤ)
    (hk : n + m = k) (M : D Λ Z) : Function.Bijective fun ψ : DerivedArrowOver g m L M => φ.comp ψ fg k := by
  have hA := (cart_isCartesianOfDegree g M).bij (𝟙 Y) g (by simp) m m (add_zero m) L
  have hB := hφ m k hk ((derivedEtalePullback Λ g).obj M)
  have hC := (cart_isCartesianOfDegree g M).bij f fg h k k (add_zero k) K
  rw [← Function.Bijective.of_comp_iff _ hA]
  have e : ((fun ψ : DerivedArrowOver g m L M => φ.comp ψ fg k) ∘ fun α : DerivedArrowOver (𝟙 Y) m L ((derivedEtalePullback Λ g).obj M) => α.comp (cartesianArrow g M) g m) =
      (fun β : DerivedArrowOver f k K ((derivedEtalePullback Λ g).obj M) => β.comp (cartesianArrow g M) fg k) ∘ fun α => φ.comp α f k := by
    funext α
    simp only [Function.comp_apply]
    exact (comp_assoc φ α (cartesianArrow g M) (by simp) (by simp) h hk (add_zero m) (add_zero k)).symm
  rw [e]; exact hC.comp hB
theorem IsPush.comp {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} (h₁ : φ.IsPush) (h₂ : ψ.IsPush) {fg k} (h hk) :
    (φ.comp ψ fg k h hk).IsPush := by
  intro m' k' hk' N
  have e : (fun χ : DerivedArrowOver (𝟙 Z) m' M N => (φ.comp ψ fg k h hk).comp χ fg k') =
      (fun ψ' : DerivedArrowOver g (m + m') L N => φ.comp ψ' fg k') ∘ fun χ => ψ.comp χ g (m + m') := by
    funext χ
    simp only [Function.comp_apply]
    exact comp_assoc φ ψ χ h (by simp) (by simp) hk rfl (by omega)
  rw [e]
  exact (h₁.bij g fg h (m + m') k' (by omega) N).comp (h₂ m' (m + m') rfl N)
theorem IsPush.of_comp {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {fg k} (h hk) (h₁ : (φ.comp ψ fg k h hk).IsPush)
    (h₂ : φ.IsPush) : ψ.IsPush := by
  intro m' j hj N
  have e : (fun χ : DerivedArrowOver (𝟙 Z) m' M N => (φ.comp ψ fg k h hk).comp χ fg (k + m')) =
      (fun ψ' : DerivedArrowOver g j L N => φ.comp ψ' fg (k + m')) ∘ fun χ => ψ.comp χ g j := by
    funext χ
    simp only [Function.comp_apply]
    exact comp_assoc φ ψ χ h (by simp) (by simp) hk hj (by omega)
  have := h₁ m' (k + m') rfl N
  rw [e] at this
  exact (Function.Bijective.of_comp_iff' (h₂.bij g fg h j (k + m') (by omega) N) _).1 this
theorem act_eq (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n) (h : m + n = k) :
    φ.act c k = ofD ((uIso Λ f).inv ≫ (φ.comp c f k).hom) := by
  unfold act
  rw [ShiftedHom.mk₀_comp]
theorem IsPush.acyc {φ : DerivedArrowOver f n K L} (h : φ.IsPush) : φ.Acyc := by
  intro n' k hk
  have e : (fun c : EtaleHypercohomology L n' => φ.act c k) = (ofD ∘ fun x : DerivedArrowOver f k K (done Λ Y) => (uIso Λ f).inv ≫ x.hom) ∘
      fun c => φ.comp c f k := by
    funext c; exact act_eq φ c hk
  rw [e]
  refine Function.Bijective.comp (Function.Bijective.comp (ofD_bijective _ _ _) ?_) (h n' k hk _)
  exact ⟨fun x y hxy => (cancel_epi _).1 hxy, fun y => ⟨(uIso Λ f).hom ≫ y, by simp [DerivedArrowOver.hom]⟩⟩
end DerivedArrowOver
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
def IsDist {K₁ K₂ K₃ : D Λ X} (a : DerivedArrowOver (𝟙 X) 0 K₂ K₁) (b : DerivedArrowOver (𝟙 X) 0 K₃ K₂) (c : DerivedArrowOver (𝟙 X) 1 K₁ K₃) : Prop :=
  ∃ (a' : K₁ ⟶ K₂) (b' : K₂ ⟶ K₃) (c' : K₃ ⟶ K₁⟦(1 : ℤ)⟧), Triangle.mk a' b' c' ∈ distTriang (D Λ X) ∧
    a = DerivedArrowOver.ofD₀ a' ∧ b = DerivedArrowOver.ofD₀ b' ∧ c = DerivedArrowOver.ofD c'
structure Tri (K₁ K₂ K₃ : D Λ X) where
  a : DerivedArrowOver (𝟙 X) 0 K₂ K₁
  b : DerivedArrowOver (𝟙 X) 0 K₃ K₂
  c : DerivedArrowOver (𝟙 X) 1 K₁ K₃
  dist : IsDist a b c
namespace Tri
variable {K₁ K₂ K₃ : D Λ X} {L₁ L₂ L₃ : D Λ Y} {f : X ⟶ Y}
def ofSES {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact) :
    Tri ((singleTerm₂ Λ X).obj S.X₁) ((singleTerm₂ Λ X).obj S.X₂) ((singleTerm₂ Λ X).obj S.X₃) where
  a := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map S.f)
  b := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map S.g)
  c := DerivedArrowOver.ofD hS.singleδ
  dist := ⟨_, _, _, hS.singleTriangle_distinguished, rfl, rfl, rfl⟩
variable (T : Tri K₁ K₂ K₃) (T' : Tri L₁ L₂ L₃)
structure Arr (f : X ⟶ Y) (φ₁ : DerivedArrowOver f 0 K₁ L₁) (φ₂ : DerivedArrowOver f 0 K₂ L₂) (φ₃ : DerivedArrowOver f 0 K₃ L₃) : Prop where
  a : T.a.comp φ₁ f 0 = φ₂.comp T'.a f 0
  b : T.b.comp φ₂ f 0 = φ₃.comp T'.b f 0
  c : T.c.comp φ₃ f 1 = φ₁.comp T'.c f 1
end Tri
end EtaleCohomologyTheory
end
end
