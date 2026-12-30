import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.DerivedAdjunction
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSections
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {T S X Y : SmallScheme₂}
def liftToEtaleBaseChange (f : X ⟶ Y) (U' : X.Etale) (U : Y.Etale) (b : U'.left ⟶ U.left) (h : b ≫ eh U = eh U' ≫ f) :
    U' ⟶ (bcE f).obj U :=
  etaleHomMk (V := (bcE f).obj U) ((etaleBaseChange_isPullback f U).lift b (eh U') h) ((etaleBaseChange_isPullback f U).lift_snd _ _ _)
set_option backward.isDefEq.respectTransparency false in
lemma liftToEtaleBaseChange_compIso_comm (f : X ⟶ Y) (U' : X.Etale) (U : Y.Etale) (b : U'.left ⟶ U.left) (h : b ≫ eh U = eh U' ≫ f) :
    (etaleBaseChangeTopIso b).inv ≫ (bcE b).map (δ3b U) ≫ (etaleBaseChangeCompIso b (eh U) (eh U' ≫ f) h).hom.app U =
      δ3b U' ≫ (bcE (eh U')).map (liftToEtaleBaseChange f U' U b h) ≫ (etaleBaseChangeCompIso (eh U') f (eh U' ≫ f) rfl).hom.app U := by
  apply e_ext
  apply etaleBaseChange_hom_ext
  · simp only [e_comp_left, Category.assoc, etaleBaseChangeCompIso_hom_fst, etaleBaseChange_map_fst_assoc]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) (etaleBaseChangeTopIso_inv_fst_3b b) (δ3b_fst U)).trans
      (Category.comp_id b))).trans ((Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) (δ3b_fst U')
      ((etaleBaseChange_isPullback f U).lift_fst _ _ _)).trans (Category.id_comp b))).symm
  · exact (e_w _).trans (e_w _).symm
set_option backward.isDefEq.respectTransparency false in
theorem S3b (f : X ⟶ Y) {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) (U' : X.Etale) (U : Y.Etale)
    (b : U'.left ⟶ U.left) (h : b ≫ eh U = eh U' ≫ f) :
    sectionsToPullbackGlobal Λ G U ≫ (Γ' Λ U.left).map ((etalePullbackPushAdj Λ b).homEquiv _ _ ((pbComp Λ b (eh U) (eh U' ≫ f) h).hom.app G ≫
      (pbComp Λ (eh U') f (eh U' ≫ f) rfl).inv.app G ≫ (pb Λ (eh U')).map a)) ≫ (pushΓ Λ b).hom.app _ =
    ((etalePullbackPushAdj Λ f).homEquiv _ _ a).hom.app (op U) ≫ F.obj.map (liftToEtaleBaseChange f U' U b h).op ≫ sectionsToPullbackGlobal Λ F U' := by
  have nat : (Γ' Λ U.left).map ((push Λ b).map ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).inv.app G ≫
      (pb Λ (eh U')).map a)) ≫ (pushΓ Λ b).hom.app ((pb Λ (eh U')).obj F) =
      (pushΓ Λ b).hom.app ((pb Λ (eh U' ≫ f)).obj G) ≫ (Γ' Λ U'.left).map
        ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).inv.app G ≫ (pb Λ (eh U')).map a) :=
    (pushΓ Λ b).hom.naturality ((pbComp Λ (eh U') f (eh U' ≫ f) rfl).inv.app G ≫ (pb Λ (eh U')).map a)
  rw [Adjunction.homEquiv_naturality_right, CategoryTheory.Functor.map_comp, Category.assoc, nat,
    reassoc_of% unit_app_diagonal_of_lift, liftToEtaleBaseChange_compIso_comm]
  have e1 : ((etalePullbackPushAdj Λ f).homEquiv _ _ a).hom.app (op U) =
      ((etalePullbackPushAdj Λ f).unit.app G).hom.app (op U) ≫ a.hom.app (op ((bcE f).obj U)) := by
    rw [Adjunction.homEquiv_unit]; rfl
  have n : ((pb Λ f).obj G).obj.map (liftToEtaleBaseChange f U' U b h).op ≫ a.hom.app (op U') =
      a.hom.app (op ((bcE f).obj U)) ≫ F.obj.map (liftToEtaleBaseChange f U' U b h).op := a.hom.naturality _
  rw [e1, Category.assoc, ← reassoc_of% n, sectionsToPullbackGlobal_naturality a U',
    ← reassoc_of% (unit_app_diagonal_comp U U' f (liftToEtaleBaseChange f U' U b h) G)]
  simp only [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app_assoc]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
set_option backward.isDefEq.respectTransparency false in
theorem etSec_arrow {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} (a : (pb Λ f).obj G ⟶ F) (U' : X.Etale) (U : Y.Etale)
    (b : U'.left ⟶ U.left) (h : b ≫ eh U = eh U' ≫ f)
    (φ : DerivedArrowOver b 0 ((derivedEtalePullback Λ (eh U')).obj ((singleTerm₂ Λ X).obj F)) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ Y).obj G)))
    (hφ : φ.comp (DerivedArrowOver.cartesianArrow (eh U) _) (eh U' ≫ f) 0 = (DerivedArrowOver.cartesianArrow (eh U') _).comp (DerivedArrowOver.ofSh a) (eh U' ≫ f) 0) (c) :
    etSec F U' (φ.act c 0) = F.obj.map (etaleHomMk (V := (bcE f).obj U) ((etaleBaseChange_isPullback f U).lift b (eh U') h)
      ((etaleBaseChange_isPullback f U).lift_snd _ _ _)).op ((((etalePullbackPushAdj Λ f).homEquiv _ _ a).hom.app (op U)) (etSec G U c)) := by
  obtain ⟨d, rfl⟩ := etSec_surj3b G U c
  have key : φ.comp (alpha3b Λ (eh U) G) b 0 (Category.comp_id b) = (alpha3b Λ (eh U') F).comp
      (DerivedArrowOver.ofSh ((pbComp Λ b (eh U) (eh U' ≫ f) h).hom.app G ≫ (pbComp Λ (eh U') f (eh U' ≫ f) rfl).inv.app G ≫
        (pb Λ (eh U')).map a)) b 0 (Category.id_comp b) := by
    apply (((DerivedArrowOver.ofSh_isCartesianOfDegree (𝟙 ((pb Λ (eh U)).obj G))).2 inferInstance).bij b (eh U' ≫ f) h 0 0 rfl _).1
    simp only
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) φ (alpha3b Λ (eh U) G) (DerivedArrowOver.ofSh _) (Category.comp_id b) (Category.id_comp (eh U)) h
      (by omega) (by omega) (by omega), alpha3b_spec, hφ, ← alpha3b_spec (eh U') F,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ (eh U') F) (DerivedArrowOver.ofSh _) (DerivedArrowOver.ofSh a) (Category.id_comp (eh U')) rfl rfl
      (by omega) (by omega) (by omega), DerivedArrowOver.ofSh_comp _ _ rfl,
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (alpha3b Λ (eh U') F) (DerivedArrowOver.ofSh _) (DerivedArrowOver.ofSh _) (Category.id_comp b) h h
      (by omega) (by omega) (by omega), DerivedArrowOver.ofSh_comp _ _ h]
    congr 2
    simp
  rw [DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) φ (alpha3b Λ (eh U) G) d (Category.comp_id b) (by omega) (by omega) (by omega), key,
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (alpha3b Λ (eh U') F) (DerivedArrowOver.ofSh _) d (Category.id_comp b) (by omega) (by omega) (by omega),
    etSec_act, etSec_act, h0Equiv_act]
  apply (sigEquiv3b Λ F U').injective
  rw [LinearEquiv.apply_symm_apply, sigEquiv3b_apply]
  obtain ⟨g, hg⟩ := (sigEquiv3b Λ G U).surjective (h0Equiv _ d)
  rw [← hg, LinearEquiv.symm_apply_apply, sigEquiv3b_apply]
  exact congrArg (fun φ => φ.hom g) (S3b f a U' U b h)
set_option backward.isDefEq.respectTransparency false in
theorem etSec_res (F : Sh Λ X) {U V : X.Etale} (a : V ⟶ U) (c) :
    etSec F V (PullbackHypercohomologyAlong.res c a.left (eh V) (e_w a)) = F.obj.map a.op (etSec F U c) := by
  have hφ : ∀ (w : V.left ⟶ X) (hw : eh V = w) (h1 : a.left ≫ eh U = w) (h2 : eh V ≫ 𝟙 X = w),
      (DerivedArrowOver.tr ((singleTerm₂ Λ X).obj F) a.left (eh U) (eh V) (e_w a)).comp (DerivedArrowOver.cartesianArrow (eh U) _) w 0 h1 =
        (DerivedArrowOver.cartesianArrow (eh V) _).comp (DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app F)) w 0 h2 := by
    intro w hw h1 h2
    subst hw
    rw [DerivedArrowOver.tr_comp_cart_eq_cart]
    have : DerivedArrowOver.ofSh ((etalePullbackIdIso Λ X).hom.app F) = DerivedArrowOver.id ((singleTerm₂ Λ X).obj F) := by
      rw [← Category.comp_id ((etalePullbackIdIso Λ X).hom.app F), ← DerivedArrowOver.ofD_degreeZero_single_map]
      exact congrArg DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map_id _)
    rw [this]
    exact (DerivedArrowOver.comp_id _).symm
  have hh : a.left ≫ eh U = eh V ≫ 𝟙 X := (e_w a).trans (Category.comp_id _).symm
  have key := etSec_arrow ((etalePullbackIdIso Λ X).hom.app F) V U a.left hh
    (DerivedArrowOver.tr ((singleTerm₂ Λ X).obj F) a.left (eh U) (eh V) (e_w a)) (hφ _ (Category.comp_id _).symm _ _) c
  have e0 := unit_conjugateEquiv Adjunction.id (etalePullbackPushAdj Λ (𝟙 X)) (etalePullbackIdIso Λ X).hom F
  rw [conjugateEquiv_pbId_eq_pushId_inv] at e0
  have e : (etalePullbackPushAdj Λ (𝟙 X)).homEquiv _ _ ((etalePullbackIdIso Λ X).hom.app F) = (pushId Λ X).inv.app F := by
    rw [Adjunction.homEquiv_unit]
    simpa using e0.symm
  rw [e] at key
  refine key.trans ?_
  rw [pushId_inv_app]
  have hL : etaleHomMk (V := (bcE (𝟙 X)).obj U) ((etaleBaseChange_isPullback (𝟙 X) U).lift a.left (eh V) hh)
      ((etaleBaseChange_isPullback (𝟙 X) U).lift_snd _ _ _) ≫ (etaleBaseChangeIdIso X).hom.app U = a :=
    e_ext (by rw [e_comp_left, etaleBaseChangeIdIso_hom_left]; exact (etaleBaseChange_isPullback (𝟙 X) U).lift_fst _ _ _)
  conv_rhs => rw [← hL, op_comp, CategoryTheory.Functor.map_comp]
  rfl
end EtaleCohomologyTheory
end
end
