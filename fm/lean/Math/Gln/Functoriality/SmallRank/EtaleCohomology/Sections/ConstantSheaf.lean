import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def globalSectionToLocallyConstant {M : ModuleCat.{0} Λ} (s : (Γ' Λ X).obj (lcSheaf X M)) : LocallyConstant X M := s
def lcEquiv (X : SmallScheme₂) (M : ModuleCat.{0} Λ) : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) 0 ≃ₗ[Λ] LocallyConstant X M :=
  h0Equiv ((cst Λ X).obj M) ≪≫ₗ ((Γ' Λ X).mapIso (lcIso X M)).toLinearEquiv
lemma lcEquiv_apply3b (M : ModuleCat.{0} Λ) (c) :
    lcEquiv X M c = globalSectionToLocallyConstant (((Γ' Λ X).map (lcκ X M)).hom (h0Equiv _ c)) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem lcEquiv_id (x : X) : lcEquiv X (ModuleCat.of Λ Λ) (DerivedArrowOver.id _) x = (1 : Λ) := by
  have e : DerivedArrowOver.id (done Λ X) = DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (𝟙 (one Λ X))) := by
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [e, lcEquiv_apply3b, h0Equiv_ofD₀, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ => globalSectionToLocallyConstant (φ.hom (1 : Λ)) x) (lcκ_unit (X := X) (ModuleCat.of Λ Λ))
set_option backward.isDefEq.respectTransparency false in
theorem lcEquiv_map {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (c) (x : X) :
    lcEquiv X N ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).act c 0) x = a (lcEquiv X M c x) := by
  rw [lcEquiv_apply3b, lcEquiv_apply3b, h0Equiv_map]
  exact congrArg (fun φ => globalSectionToLocallyConstant (((Γ' Λ X).map φ).hom (h0Equiv _ c)) x) (lcκ_nat (X := X) a)
variable (Λ) in
def lcψ (f : X ⟶ Y) (M : ModuleCat.{0} Λ) : lcSheaf Y M ⟶ (push Λ f).obj (lcSheaf X M) :=
  ⟨{ app := fun V => ModuleCat.ofHom (LocallyConstant.comapₗ Λ (etaleBaseChangeFst f V.unop).base.hom)
     naturality := fun V W a => by
       apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; apply LocallyConstant.ext; intro w
       have h : etaleBaseChangeFst f V.unop (((bcE f).map a.unop).left w) = a.unop.left (etaleBaseChangeFst f W.unop w) := by
         rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, etaleBaseChange_map_fst]
       exact (congrArg (presheafSectionToLocallyConstant (V := V.unop) s) h).symm }⟩
lemma etaleBaseChangeTopIso_inv_fst_3b (f : X ⟶ Y) : (etaleBaseChangeTopIso f).inv.left ≫ etaleBaseChangeFst f (top Y) = f := by
  have h1 : etaleBaseChangeFst f (top Y) = eh ((bcE f).obj (top Y)) ≫ f :=
    (Category.comp_id _).symm.trans (etaleBaseChange_isPullback f (top Y)).w
  rw [h1]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (e_w (etaleBaseChangeTopIso f).inv)).trans (Category.id_comp f))
set_option backward.isDefEq.respectTransparency false in
theorem constToLocallyConstant_pullback (f : X ⟶ Y) (M : ModuleCat.{0} Λ) :
    (etalePullbackPushAdj Λ f).homEquiv _ _ ((constantSheafPullbackIso Λ f).hom.app M) ≫ (push Λ f).map (lcκ X M) = lcκ Y M ≫ lcψ Λ f M := by
  apply ((cstAdj Λ Y).homEquiv _ _).injective
  have h := cstAdj_homEquiv_constantSheafPullbackIso f M _ ((constantSheafPullbackIso Λ f).hom.app M)
  simp only [Iso.inv_hom_id_app, Adjunction.comp_homEquiv] at h
  have h2 : (cstAdj Λ Y).homEquiv _ _ ((etalePullbackPushAdj Λ f).homEquiv _ _ ((constantSheafPullbackIso Λ f).hom.app M)) =
      (cstAdj Λ X).homEquiv _ _ (𝟙 _) ≫ ((pushΓ Λ f).app _).inv := (Iso.eq_comp_inv ((pushΓ Λ f).app _)).2 h.symm
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right, h2]
  simp only [Iso.app_inv, Category.assoc]
  rw [show (pushΓ Λ f).inv.app _ ≫ (Γ' Λ Y).map ((push Λ f).map (lcκ X M)) =
      (Γ' Λ X).map (lcκ X M) ≫ (pushΓ Λ f).inv.app _ from ((pushΓ Λ f).inv.naturality (lcκ X M)).symm]
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right, Category.id_comp, lcκ, Equiv.apply_symm_apply,
    lcκ, Equiv.apply_symm_apply]
  exact ModuleCat.hom_ext (LinearMap.ext fun m => LocallyConstant.ext fun w => rfl)
set_option backward.isDefEq.respectTransparency false in
theorem lcEquiv_act (f : X ⟶ Y) (M : ModuleCat.{0} Λ) (c) (x : X) :
    lcEquiv X M ((DerivedArrowOver.cst f M).act c 0) x = lcEquiv Y M c (f x) := by
  rw [lcEquiv_apply3b, lcEquiv_apply3b, DerivedArrowOver.cst, h0Equiv_act]
  have n := congrArg (fun φ => φ.hom (((Γ' Λ Y).map ((etalePullbackPushAdj Λ f).homEquiv _ _ ((constantSheafPullbackIso Λ f).hom.app M))).hom
    (h0Equiv _ c))) ((pushΓ Λ f).hom.naturality (lcκ X M))
  have E := congrArg (fun φ => ((Γ' Λ Y).map φ).hom (h0Equiv _ c)) (constToLocallyConstant_pullback f M)
  have key : ((Γ' Λ X).map (lcκ X M)).hom (((pushΓ Λ f).hom.app _).hom (((Γ' Λ Y).map
      ((etalePullbackPushAdj Λ f).homEquiv _ _ ((constantSheafPullbackIso Λ f).hom.app M))).hom (h0Equiv _ c))) =
      ((pushΓ Λ f).hom.app (lcSheaf X M)).hom (((Γ' Λ Y).map (lcψ Λ f M)).hom
        (((Γ' Λ Y).map (lcκ Y M)).hom (h0Equiv _ c))) :=
    n.symm.trans (congrArg ((pushΓ Λ f).hom.app (lcSheaf X M)).hom E)
  refine (congrArg (fun s => globalSectionToLocallyConstant s x) key).trans ?_
  exact congrArg (globalSectionToLocallyConstant (((Γ' Λ Y).map (lcκ Y M)).hom (h0Equiv _ c)))
    (show etaleBaseChangeFst f (top Y) ((etaleBaseChangeTopIso f).inv.left x) = f x by rw [← Scheme.Hom.comp_apply, etaleBaseChangeTopIso_inv_fst_3b]; rfl)
end EtaleCohomologyTheory
