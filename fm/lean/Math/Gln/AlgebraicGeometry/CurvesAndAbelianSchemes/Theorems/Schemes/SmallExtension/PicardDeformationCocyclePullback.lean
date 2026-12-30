import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CochainPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.CechPicardObstruction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.UnitIsoConjugateGlobalOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.FibreReadingOperations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TransitionCocycle
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry Opposite TopologicalSpace"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.resLE_comp_ι Scheme.Opens.topIso_inv morphismRestrict_ι Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Hom.appTop Scheme.Opens.topIso_hom Scheme.homOfLE_homOfLE Scheme.Modules.pullbackCongr Scheme.homOfLE_app Scheme.Modules Scheme.Opens Scheme.homOfLE_ι Scheme.Hom.resLE_app_top Scheme.Hom.appLE Scheme.Modules.pullbackComp Scheme.Modules.pullbackUnitIso Scheme.Modules.CechTrivialisation Scheme.Modules.homEquiv_symm_app_pullbackLocalSection Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Scheme.Modules.pullbackUnitIso_conj_app_top_one_eq_appTop"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.resLE_comp_ι Opens.topIso_inv ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app topIso_hom Modules.Hom topIso Modules.Hom.id_app Modules.Hom.app Hom.appTop Opens.topIso_hom homOfLE_homOfLE Hom.comp_app Modules.pullbackCongr homOfLE_app Modules Opens homOfLE_ι Hom.resLE_app_top restrict Hom.appLE PresheafOfModules Modules.pullbackComp OrderedAffineCover Modules.pullbackUnitIso Modules.CechTrivialisation Modules.homEquiv_symm_app_pullbackLocalSection Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Modules.pullbackUnitIso_conj_app_top_one_eq_appTop"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback presheaf Hom.comp_app Hom pseudofunctor_associativity Hom.id_app Hom.app pullbackCongr pullbackPushforwardAdjunction restrict map_smul pullbackComp pullbackUnitIso unitAutSection CechTrivialisation pullbackLocalSection pullbackLocalSection_app homEquiv_symm_app_pullbackLocalSection pullbackComp_hom_app_comp_pullbackUnitIso_hom pullbackUnitIso_conj_app_top_one_eq_appTop"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {Y : Scheme.{u}}

noncomputable def unitEndApp (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : (W : Scheme.{u}).presheaf.obj (op ⊤) :=
  (e.hom.val.app (op ⊤)).hom x

theorem unitAutSection_eq (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e = W.topIso.hom.hom (unitEndApp W e 1) := rfl

theorem unitEndApp_mul (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x y : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W e (x * y) = x * unitEndApp W e y :=
  ((e.hom.val.app (op ⊤)).hom).map_smul (show ((W : Scheme.{u}).ringCatSheaf.val.obj (op ⊤)) from x) y

theorem unitEndApp_trans (W : Y.Opens)
    (e e' : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W (e ≪≫ e') x = unitEndApp W e' (unitEndApp W e x) := by
  simp only [unitEndApp, Iso.trans_hom, SheafOfModules.comp_val, PresheafOfModules.comp_app]
  rfl

theorem unitEndApp_refl (W : Y.Opens) (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W (Iso.refl _) x = x := by
  simp only [unitEndApp, Iso.refl_hom, SheafOfModules.id_val, PresheafOfModules.id_app]
  rfl

theorem unitAutSection_trans (W : Y.Opens)
    (e e' : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W (e ≪≫ e') = unitAutSection W e * unitAutSection W e' := by
  rw [unitAutSection_eq, unitAutSection_eq, unitAutSection_eq, ← map_mul, unitEndApp_trans, ← unitEndApp_mul, mul_one]

theorem unitAutSection_refl (W : Y.Opens) :
    unitAutSection W (Iso.refl _) = 1 := by
  rw [unitAutSection_eq, unitEndApp_refl, map_one]

theorem unitAutSection_symm_mul (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e.symm * unitAutSection W e = 1 := by
  rw [← unitAutSection_trans, Iso.symm_self_id, unitAutSection_refl]

theorem unitAutSection_mul_symm (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e * unitAutSection W e.symm = 1 := by
  rw [← unitAutSection_trans, Iso.self_symm_id, unitAutSection_refl]

theorem isUnit_unitAutSection (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    IsUnit (unitAutSection W e) :=
  ⟨⟨_, _, unitAutSection_mul_symm W e, unitAutSection_symm_mul W e⟩, rfl⟩

end AlgebraicGeometry.Scheme.Modules

namespace UnitAutSectionTransition

section coh

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma pullbackCongr_hom_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).hom.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma pullbackCongr_inv_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).inv.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma assoc_app {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) ≫
      (pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj N) ≫ (pullbackComp (f ≫ g) h).hom.app N =
    (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) := by
  have := NatTrans.congr_app (pseudofunctor_associativity f g h) N
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    eqToHom_app] at this
  erw [Category.id_comp] at this
  exact (Iso.inv_comp_eq ((pullbackComp f (g ≫ h)).app N)).1 this

lemma assoc_app'' {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) =
      (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) ≫ (pullbackComp (f ≫ g) h).inv.app N ≫
        (pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj N) := by
  have h1 := assoc_app f g h N
  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) :=
    (Scheme.Modules.pullback f).mapIso ((pullbackComp g h).app N)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) :=
    (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N)
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) ≅
      (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N := (pullbackComp (f ≫ g) h).app N
  let δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) ≅
      (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N := (pullbackComp f (g ≫ h)).app N
  let η : (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N ≅ (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N :=
    eqToIso (by rw [Category.assoc])
  have h2 : α.symm ≪≫ β ≪≫ γ = δ ≪≫ η := Iso.ext h1
  have h3 : α.symm = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by
    calc α.symm = (α.symm ≪≫ β ≪≫ γ) ≪≫ (γ.symm ≪≫ β.symm) := by simp
      _ = (δ ≪≫ η) ≪≫ (γ.symm ≪≫ β.symm) := by rw [h2]
      _ = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by simp
  have h4 := congrArg Iso.hom h3
  simpa [α, β, γ, δ, η, eqToIso] using h4

lemma comp_congr_right (f : T' ⟶ T) {g g' : T ⟶ A'} (H : g = g') (N : A'.Modules) :
    (pullbackComp f g).inv.app N ≫ eqToHom (by rw [H]) ≫ (pullbackComp f g').hom.app N =
      eqToHom (by rw [H]) := by
  subst H; simpa using (pullbackComp f g).inv_hom_id_app N

lemma comp_congr_left {f f' : T' ⟶ T} (H : f = f') (g : T ⟶ A') (N : A'.Modules) :
    (pullbackComp f g).inv.app N ≫
        eqToHom (show (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N) =
          (Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback g).obj N) by rw [H]) =
      eqToHom (by rw [H]) ≫ (pullbackComp f' g).inv.app N := by
  subst H; simp

lemma congr_unit {f f' : T' ⟶ T} (H : f = f') :
    (pullbackCongr H).hom.app (SheafOfModules.unit T.ringCatSheaf) ≫ (pullbackUnitIso f').hom =
      (pullbackUnitIso f).hom := by
  subst H; simp [pullbackCongr]

lemma congr_nat {f f' : T' ⟶ T} (H : f = f') {M N : T.Modules} (φ : M ⟶ N) :
    (pullbackCongr H).hom.app M ≫ (Scheme.Modules.pullback f').map φ =
      (Scheme.Modules.pullback f).map φ ≫ (pullbackCongr H).hom.app N := by
  subst H; simp [pullbackCongr]

end coh

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules"

section conj
variable {X Z : Scheme.{u}} (φ : X ⟶ Z)

def toU (U : Z.Opens) (g : Z.presheaf.obj (op U)) :
    Γ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules), U) := g

theorem pullbackUnitIso_hom_app_pullbackLocalSection (U : Z.Opens) (g : Z.presheaf.obj (op U)) :
    (pullbackUnitIso φ).hom.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ (toU U g)) =
      toU (φ ⁻¹ᵁ U) ((φ.app U).hom g) := by
  have h1 : (pullbackUnitIso φ).hom =
      ((pullbackPushforwardAdjunction φ).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit φ.toRingCatSheafHom) := rfl
  rw [h1, Scheme.Modules.homEquiv_symm_app_pullbackLocalSection]
  rfl

theorem pullbackUnitIso_inv_app_one (U : Z.Opens) :
    (pullbackUnitIso φ).inv.app (φ ⁻¹ᵁ U) (toU (φ ⁻¹ᵁ U) 1) = pullbackLocalSection φ (toU U 1) := by
  have h := pullbackUnitIso_hom_app_pullbackLocalSection φ U 1
  rw [map_one] at h
  rw [← h, ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app,
    CategoryTheory.id_apply]

end conj

variable {Y : Scheme.{u}}

noncomputable def unitIsoSection (W : Y.Opens)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) : Γ(Y, W) :=
  unitAutSection W E

section UnitAutSectionModules
variable (W : Y.Opens)
  (E E' : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf))

theorem unitIsoSection_trans : unitIsoSection W (E ≪≫ E') = unitIsoSection W E * unitIsoSection W E' := unitAutSection_trans W E E'

theorem isUnit_unitIsoSection : IsUnit (unitIsoSection W E) := isUnit_unitAutSection W E

theorem unitIsoSection_eq : unitIsoSection W E = W.topIso.hom.hom (unitEndApp W E 1) := rfl

end UnitAutSectionModules

lemma presheaf_map_op_apply_eq {U V : Y.Opens} (f g : U ⟶ V) (x : Y.presheaf.obj (op V)) :
    (Y.presheaf.map f.op).hom x = (Y.presheaf.map g.op).hom x := by
  rw [Subsingleton.elim f g]

lemma presheaf_comp_apply_eq {U V V' W : Y.Opens} (f : V ⟶ U) (g : W ⟶ V) (f' : V' ⟶ U) (g' : W ⟶ V')
    (x : Y.presheaf.obj (op U)) :
    (Y.presheaf.map f.op ≫ Y.presheaf.map g.op).hom x = (Y.presheaf.map f'.op ≫ Y.presheaf.map g'.op).hom x := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Subsingleton.elim (g ≫ f) (g' ≫ f')]

theorem unitAutSection_conj {W W' : Y.Opens} (h' : W' ≤ W)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) :
    unitIsoSection W' ((pullbackUnitIso (Y.homOfLE h')).symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE h')).mapIso E ≪≫ pullbackUnitIso (Y.homOfLE h')) =
      (Y.presheaf.map (homOfLE h').op).hom (unitIsoSection W E) := by

  have step : unitEndApp W' (show @Iso ((W' : Scheme.{u}).Modules) _ _ _ from
      (pullbackUnitIso (Y.homOfLE h')).symm ≪≫
      (Scheme.Modules.pullback (Y.homOfLE h')).mapIso E ≪≫ pullbackUnitIso (Y.homOfLE h')) 1 =
      ((Y.homOfLE h').appTop).hom (unitEndApp W E 1) := by
    change ((pullbackUnitIso (Y.homOfLE h')).inv ≫ (Scheme.Modules.pullback (Y.homOfLE h')).map E.hom ≫
        (pullbackUnitIso (Y.homOfLE h')).hom).app ((Y.homOfLE h') ⁻¹ᵁ ⊤) (toU ((Y.homOfLE h') ⁻¹ᵁ ⊤) 1) =
      toU ((Y.homOfLE h') ⁻¹ᵁ ⊤) (((Y.homOfLE h').app ⊤).hom (Scheme.Modules.Hom.app E.hom ⊤ (toU ⊤ 1)))
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
      CategoryTheory.comp_apply, pullbackUnitIso_inv_app_one, ← pullbackLocalSection_app]
    exact pullbackUnitIso_hom_app_pullbackLocalSection (Y.homOfLE h') ⊤ _
  rw [unitIsoSection_eq, unitIsoSection_eq, step]

  simp only [Scheme.Hom.appTop, Scheme.homOfLE_app, Scheme.Opens.topIso_hom, ← CategoryTheory.comp_apply]
  exact presheaf_comp_apply_eq _ _ _ _ _

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules"

section G
variable {Y V B : Scheme.{u}} (𝓜 : Y.Modules)

noncomputable def genRestrict (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    (Scheme.Modules.pullback j).obj 𝓜 ≅ SheafOfModules.unit B.ringCatSheaf :=
  ((pullbackCongr e).app 𝓜).symm ≪≫ ((pullbackComp k ι).app 𝓜).symm ≪≫
    (Scheme.Modules.pullback k).mapIso τ ≪≫ pullbackUnitIso k

theorem genRestrict_comp (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf)
    {B' : Scheme.{u}} (q : B' ⟶ B) (j' : B' ⟶ Y) (e' : q ≫ j = j') (k' : B' ⟶ V) (Hk : q ≫ k = k')
    (e'' : k' ≫ ι = j') :
    genRestrict 𝓜 ι j' k' e'' τ =
      ((pullbackComp q j).app 𝓜 ≪≫ (pullbackCongr e').app 𝓜).symm ≪≫
        (Scheme.Modules.pullback q).mapIso (genRestrict 𝓜 ι j k e τ) ≪≫ pullbackUnitIso q := by
  subst e e' Hk
  have natinv := (pullbackComp q k).inv.naturality τ.hom
  simp only [Functor.comp_map] at natinv
  have u := Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom q k
  apply Iso.ext
  simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, pullbackCongr_inv_app_eq, eqToHom_refl, Category.id_comp]
  simp only [Functor.comp_obj, Category.assoc]
  erw [assoc_app'' q k ι 𝓜]
  simp only [Functor.comp_obj, Category.assoc]
  erw [← reassoc_of% natinv]
  erw [← u]
  erw [Iso.inv_hom_id_app_assoc]
  erw [Iso.inv_hom_id_app_assoc]

end G

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules"

section isoAlgebra
variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

lemma conj_symm_trans_conj {M : C} {N U : D} {I : C} (κ : F.obj M ≅ N) (ε : F.obj I ≅ U) (Ra Rb : M ≅ I) :
    (κ.symm ≪≫ F.mapIso Ra ≪≫ ε).symm ≪≫ (κ.symm ≪≫ F.mapIso Rb ≪≫ ε) =
      ε.symm ≪≫ F.mapIso (Ra.symm ≪≫ Rb) ≪≫ ε := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

lemma symm_trans_trans_symm_trans {M I : C} (Ra Rb Rc : M ≅ I) :
    (Ra.symm ≪≫ Rb) ≪≫ (Rb.symm ≪≫ Rc) = Ra.symm ≪≫ Rc := by
  simp

end isoAlgebra

variable {Y : Scheme.{u}}

variable {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules} (τ : CechTrivialisation 𝒱 𝓜)

theorem restrict_eq_genRestrict {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    τ.restrict h = genRestrict 𝓜 (𝒱.U a).ι W.ι (Y.homOfLE h) (Y.homOfLE_ι h) (τ a) := rfl

noncomputable def κiso (𝓜 : Y.Modules) {W W' : Y.Opens} (h' : W' ≤ W) :
    (Scheme.Modules.pullback (Y.homOfLE h')).obj ((Scheme.Modules.pullback W.ι).obj 𝓜) ≅
      (Scheme.Modules.pullback W'.ι).obj 𝓜 :=
  (pullbackComp (Y.homOfLE h') W.ι).app 𝓜 ≪≫ (pullbackCongr (Y.homOfLE_ι h')).app 𝓜

theorem restrict_trans {a : 𝒱.ι} {W W' : Y.Opens} (h : W ≤ 𝒱.U a) (h' : W' ≤ W) :
    τ.restrict (h'.trans h) =
      (κiso 𝓜 h').symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE h')).mapIso (τ.restrict h) ≪≫ pullbackUnitIso (Y.homOfLE h') := by
  rw [restrict_eq_genRestrict, restrict_eq_genRestrict]
  exact genRestrict_comp 𝓜 (𝒱.U a).ι W.ι (Y.homOfLE h) (Y.homOfLE_ι h) (τ a) (Y.homOfLE h') W'.ι
    (Y.homOfLE_ι h') (Y.homOfLE (h'.trans h)) (Scheme.homOfLE_homOfLE Y h' h) (Y.homOfLE_ι (h'.trans h))

noncomputable def θ (W : Y.Opens) (a b : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) : Γ(Y, W) :=
  unitIsoSection W ((τ.restrict ha).symm ≪≫ τ.restrict hb)

theorem transition_eq_θ (s : 𝒱.Idx 1) :
    τ.transition s = θ τ (𝒱.inter s) (s.1 0) (s.1 1) (𝒱.inter_le s 0) (𝒱.inter_le s 1) := rfl

theorem θ_res {W W' : Y.Opens} (h' : W' ≤ W) (a b : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) :
    (Y.presheaf.map (homOfLE h').op).hom (θ τ W a b ha hb) = θ τ W' a b (h'.trans ha) (h'.trans hb) := by
  rw [θ, θ, restrict_trans τ ha h', restrict_trans τ hb h', conj_symm_trans_conj, unitAutSection_conj]

theorem θ_mul (W : Y.Opens) (a b c : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb hb' : W ≤ 𝒱.U b) (hc : W ≤ 𝒱.U c) :
    θ τ W a b ha hb * θ τ W b c hb' hc = θ τ W a c ha hc := by
  rw [θ, θ, θ, show τ.restrict hb' = τ.restrict hb from rfl, ← unitIsoSection_trans, symm_trans_trans_symm_trans]

theorem isUnit_transition (s : 𝒱.Idx 1) : IsUnit (τ.transition s) := by
  rw [transition_eq_θ]; exact isUnit_unitIsoSection _ _

theorem cocycle (r : 𝒱.Idx 2) :
    (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 2)).op).hom (τ.transition (𝒱.face r 2)) *
        (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 0)).op).hom (τ.transition (𝒱.face r 0)) =
      (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 1)).op).hom (τ.transition (𝒱.face r 1)) := by
  rw [transition_eq_θ, transition_eq_θ, transition_eq_θ, θ_res, θ_res, θ_res]
  exact θ_mul τ (𝒱.inter r) (r.1 0) (r.1 1) (r.1 2) _ _ _ _

end UnitAutSectionTransition

namespace RefinementRestriction
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.UnitAutSectionTransition"

section generic
variable {Y Y' : Scheme.{u}} (𝓜 : Y.Modules) (h : Y' ⟶ Y)

theorem genRestrict_congr_k {V B : Scheme.{u}} (ι : V ⟶ Y) (j : B ⟶ Y) {k k' : B ⟶ V} (H : k = k')
    (e : k ≫ ι = j) (e' : k' ≫ ι = j)
    (τc : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    genRestrict 𝓜 ι j k e τc = genRestrict 𝓜 ι j k' e' τc := by
  subst H; rfl

set_option backward.isDefEq.respectTransparency false in

theorem genRestrict_precomp {V V' B : Scheme.{u}} (ι : V ⟶ Y) (ι' : V' ⟶ Y') (k₁ : V' ⟶ V)
    (e₁ : k₁ ≫ ι = ι' ≫ h)
    (τc : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf)
    (j : B ⟶ Y') (k₂ : B ⟶ V') (e₂ : k₂ ≫ ι' = j) (e₃ : (k₂ ≫ k₁) ≫ ι = j ≫ h) :
    genRestrict ((Scheme.Modules.pullback h).obj 𝓜) ι' j k₂ e₂
        ((pullbackComp ι' h).app 𝓜 ≪≫ genRestrict 𝓜 ι (ι' ≫ h) k₁ e₁ τc) =
      (pullbackComp j h).app 𝓜 ≪≫ genRestrict 𝓜 ι (j ≫ h) (k₂ ≫ k₁) e₃ τc := by
  subst e₂
  have key := genRestrict_comp 𝓜 ι (ι' ≫ h) k₁ e₁ τc k₂ ((k₂ ≫ ι') ≫ h) (by rw [Category.assoc]) (k₂ ≫ k₁)
    rfl e₃
  rw [key]
  have A := assoc_app k₂ ι' h 𝓜

  have h4 : (pullbackComp k₂ ι').inv.app ((Scheme.Modules.pullback h).obj 𝓜) ≫
      (Scheme.Modules.pullback k₂).map ((pullbackComp ι' h).hom.app 𝓜) =
      (pullbackComp (k₂ ≫ ι') h).hom.app 𝓜 ≫
        eqToHom (show (Scheme.Modules.pullback ((k₂ ≫ ι') ≫ h)).obj 𝓜 = (Scheme.Modules.pullback (k₂ ≫ ι' ≫ h)).obj 𝓜
          by rw [Category.assoc]) ≫
        (pullbackComp k₂ (ι' ≫ h)).inv.app 𝓜 := by
    erw [← cancel_epi ((pullbackComp k₂ ι').hom.app ((Scheme.Modules.pullback h).obj 𝓜)),
      Iso.hom_inv_id_app_assoc]
    erw [← cancel_epi ((Scheme.Modules.pullback k₂).map ((pullbackComp ι' h).inv.app 𝓜)), ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    erw [reassoc_of% A]
    simp [eqToHom_trans]
  apply Iso.ext
  simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, pullbackCongr_inv_app_eq,
    eqToHom_refl, Category.id_comp, Category.assoc]
  erw [reassoc_of% h4]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

end generic

end RefinementRestriction

namespace RefinementTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.UnitAutSectionTransition FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.RefinementRestriction"

section isoAlgebra
variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

lemma trans_symm_trans_trans {A B U U' : C} (c : A ≅ B) (G₀ : B ≅ U) (G₁ : B ≅ U') :
    (c ≪≫ G₀).symm ≪≫ (c ≪≫ G₁) = G₀.symm ≪≫ G₁ := by
  apply Iso.ext; simp

lemma conj_trans_conj_eq_refl {I : C} {U : D} (ε : F.obj I ≅ U) {M : C} (Ra Rb : M ≅ I) :
    (ε.symm ≪≫ F.mapIso (Rb.symm ≪≫ Ra) ≪≫ ε) ≪≫ (ε.symm ≪≫ F.mapIso (Ra.symm ≪≫ Rb) ≪≫ ε) = Iso.refl _ := by
  apply Iso.ext
  simp

end isoAlgebra

variable {X Y : Scheme.{u}}

theorem unitIsoSection_eq_one_of_eq_refl (W : X.Opens)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) (hE : E = Iso.refl _) :
    unitIsoSection W E = 1 := by
  subst hE; exact unitAutSection_refl W

theorem unitIsoSection_symm_self (W : X.Opens) {A : (W : Scheme.{u}).Modules}
    (G : A ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) : unitIsoSection W (G.symm ≪≫ G) = 1 :=
  unitIsoSection_eq_one_of_eq_refl W _ (Iso.symm_self_id G)

lemma topIso_hom_inv_apply (U : X.Opens) (x : Γ(X, U)) : U.topIso.hom.hom (U.topIso.inv.hom x) = x := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id, RingHom.id_apply]

theorem unitIsoSection_resLE (h : X ⟶ Y) {W : Y.Opens} {W' : X.Opens} (hle : W' ≤ h ⁻¹ᵁ W)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) :
    (X.presheaf.map (homOfLE hle).op).hom ((h.app W).hom (unitIsoSection W E)) =
      unitIsoSection W' ((pullbackUnitIso (h.resLE W W' hle)).symm ≪≫
        (Scheme.Modules.pullback (h.resLE W W' hle)).mapIso E ≪≫ pullbackUnitIso (h.resLE W W' hle)) := by
  have step := AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_conj_app_top_one_eq_appTop (h.resLE W W' hle) E
  rw [unitIsoSection_eq, unitIsoSection_eq]
  change _ = W'.topIso.hom.hom (((show SheafOfModules.unit (W' : Scheme.{u}).ringCatSheaf ≅
      SheafOfModules.unit (W' : Scheme.{u}).ringCatSheaf from
      (pullbackUnitIso (h.resLE W W' hle)).symm ≪≫
        (Scheme.Modules.pullback (h.resLE W W' hle)).mapIso E ≪≫ pullbackUnitIso (h.resLE W W' hle)).hom.val.app
          (op ⊤)).hom (1 : (W' : Scheme.{u}).presheaf.obj (op ⊤)))
  erw [step]
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv,
    Scheme.Hom.appLE, ← CategoryTheory.comp_apply]
  have key : ∀ {U U' : X.Opens} (a : U' ⟶ U) (b : U ⟶ U') (z : X.presheaf.obj (op U)),
      (X.presheaf.map b.op).hom ((X.presheaf.map a.op).hom z) = z := by
    intro U U' a b z
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (b ≫ a) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  simp only [Category.assoc, CategoryTheory.comp_apply]
  erw [key]
  rfl

theorem sortIdx_fin_two (h : X ⟶ Y) (𝒱 : Y.OrderedAffineCover) (𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝒱.ι)
    (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)) :
    (lam (s.1 0) < lam (s.1 1) →
      (𝒲.sortIdx 𝒱 lam s hinj).1 0 = lam (s.1 0) ∧ (𝒲.sortIdx 𝒱 lam s hinj).1 1 = lam (s.1 1)) ∧
    (lam (s.1 1) < lam (s.1 0) →
      (𝒲.sortIdx 𝒱 lam s hinj).1 0 = lam (s.1 1) ∧ (𝒲.sortIdx 𝒱 lam s hinj).1 1 = lam (s.1 0)) := by
  have e0 : (𝒲.sortIdx 𝒱 lam s hinj).1 0 = lam (s.1 (Tuple.sort (lam ∘ s.1) 0)) := rfl
  have e1 : (𝒲.sortIdx 𝒱 lam s hinj).1 1 = lam (s.1 (Tuple.sort (lam ∘ s.1) 1)) := rfl
  have hm : (𝒲.sortIdx 𝒱 lam s hinj).1 0 < (𝒲.sortIdx 𝒱 lam s hinj).1 1 :=
    (𝒲.sortIdx 𝒱 lam s hinj).2 (show (0 : Fin 2) < 1 by decide)
  have hσ : Tuple.sort (lam ∘ s.1) 0 ≠ Tuple.sort (lam ∘ s.1) 1 :=
    fun H => absurd ((Tuple.sort (lam ∘ s.1)).injective H) (by decide)
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two (Tuple.sort (lam ∘ s.1) 0) with h0 | h0 <;> rcases two (Tuple.sort (lam ∘ s.1) 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hσ
  · rw [h0] at e0; rw [h1] at e1
    rw [e0, e1] at hm
    exact ⟨fun _ => ⟨e0, e1⟩, fun hlt => absurd (hlt.trans hm) (lt_irrefl _)⟩
  · rw [h0] at e0; rw [h1] at e1
    rw [e0, e1] at hm
    exact ⟨fun hlt => absurd (hlt.trans hm) (lt_irrefl _), fun _ => ⟨e0, e1⟩⟩
  · exact absurd (h0.trans h1.symm) hσ

section main
variable (h : X ⟶ Y) (𝒱 : Y.OrderedAffineCover) (𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝒱.ι)
  (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w)) (𝓜 : Y.Modules) (τ : CechTrivialisation 𝒱 𝓜)

noncomputable def jw (w : 𝒲.ι) : (𝒲.U w : Scheme.{u}) ⟶ (𝒱.U (lam w) : Scheme.{u}) :=
  X.homOfLE (hlam w) ≫ h ∣_ 𝒱.U (lam w)

theorem coverRefinementMap_comp_inclusion (w : 𝒲.ι) : jw h 𝒱 𝒲 lam hlam w ≫ (𝒱.U (lam w)).ι = (𝒲.U w).ι ≫ h := by
  rw [jw, Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]

noncomputable def tauP : CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj 𝓜) := fun w =>
  (pullbackComp (𝒲.U w).ι h).app 𝓜 ≪≫
    genRestrict 𝓜 (𝒱.U (lam w)).ι ((𝒲.U w).ι ≫ h) (jw h 𝒱 𝒲 lam hlam w) (coverRefinementMap_comp_inclusion h 𝒱 𝒲 lam hlam w) (τ (lam w))

theorem genRestrict_chart_congr {B : Scheme.{u}} {a b : 𝒱.ι} (hab : a = b) (j : B ⟶ Y)
    (k : B ⟶ (𝒱.U a : Scheme.{u})) (k' : B ⟶ (𝒱.U b : Scheme.{u}))
    (e : k ≫ (𝒱.U a).ι = j) (e' : k' ≫ (𝒱.U b).ι = j) :
    genRestrict 𝓜 (𝒱.U a).ι j k e (τ a) = genRestrict 𝓜 (𝒱.U b).ι j k' e' (τ b) := by
  subst hab
  obtain rfl : k = k' := by rw [← cancel_mono (𝒱.U a).ι]; exact e.trans e'.symm
  rfl

theorem pullbackTrivialization_restrict (w : 𝒲.ι) {W' : X.Opens} (hle : W' ≤ 𝒲.U w) :
    (tauP h 𝒱 𝒲 lam hlam 𝓜 τ).restrict hle =
      (pullbackComp W'.ι h).app 𝓜 ≪≫
        genRestrict 𝓜 (𝒱.U (lam w)).ι (W'.ι ≫ h) (X.homOfLE hle ≫ jw h 𝒱 𝒲 lam hlam w)
          (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι]) (τ (lam w)) := by
  rw [restrict_eq_genRestrict]
  exact genRestrict_precomp 𝓜 h (𝒱.U (lam w)).ι (𝒲.U w).ι (jw h 𝒱 𝒲 lam hlam w) (coverRefinementMap_comp_inclusion h 𝒱 𝒲 lam hlam w)
    (τ (lam w)) W'.ι (X.homOfLE hle) (X.homOfLE_ι hle) _

theorem pullbackTrivialization_transition (s : 𝒲.Idx 1) :
    (tauP h 𝒱 𝒲 lam hlam 𝓜 τ).transition s =
      unitIsoSection (𝒲.inter s)
        ((genRestrict 𝓜 (𝒱.U (lam (s.1 0))).ι ((𝒲.inter s).ι ≫ h)
            (X.homOfLE (𝒲.inter_le s 0) ≫ jw h 𝒱 𝒲 lam hlam (s.1 0))
            (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι]) (τ (lam (s.1 0)))).symm ≪≫
          genRestrict 𝓜 (𝒱.U (lam (s.1 1))).ι ((𝒲.inter s).ι ≫ h)
            (X.homOfLE (𝒲.inter_le s 1) ≫ jw h 𝒱 𝒲 lam hlam (s.1 1))
            (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι]) (τ (lam (s.1 1)))) := by
  rw [transition_eq_θ, θ, pullbackTrivialization_restrict, pullbackTrivialization_restrict]
  refine congrArg (unitIsoSection (𝒲.inter s)) ?_
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv]
  erw [Category.assoc, Iso.inv_hom_id_app_assoc]
  try rfl

theorem clause_T0 (s : 𝒲.Idx 1) (hs : lam (s.1 0) = lam (s.1 1)) :
    (tauP h 𝒱 𝒲 lam hlam 𝓜 τ).transition s = 1 := by
  rw [pullbackTrivialization_transition,
    genRestrict_chart_congr 𝒱 𝓜 τ hs ((𝒲.inter s).ι ≫ h) _ (X.homOfLE (𝒲.inter_le s 1) ≫ jw h 𝒱 𝒲 lam hlam (s.1 1)) _
      (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι])]
  exact unitIsoSection_symm_self _ _

theorem symm_trans_eq_conj (s : 𝒲.Idx 1) (t : 𝒱.Idx 1) (hWt : 𝒲.inter s ≤ h ⁻¹ᵁ 𝒱.inter t)
    (i₀ i₁ : Fin 2) (h₀ : t.1 i₀ = lam (s.1 0)) (h₁ : t.1 i₁ = lam (s.1 1)) :
    (genRestrict 𝓜 (𝒱.U (lam (s.1 0))).ι ((𝒲.inter s).ι ≫ h)
            (X.homOfLE (𝒲.inter_le s 0) ≫ jw h 𝒱 𝒲 lam hlam (s.1 0))
            (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι]) (τ (lam (s.1 0)))).symm ≪≫
          genRestrict 𝓜 (𝒱.U (lam (s.1 1))).ι ((𝒲.inter s).ι ≫ h)
            (X.homOfLE (𝒲.inter_le s 1) ≫ jw h 𝒱 𝒲 lam hlam (s.1 1))
            (by rw [Category.assoc, coverRefinementMap_comp_inclusion, ← Category.assoc, Scheme.homOfLE_ι]) (τ (lam (s.1 1))) =
      (pullbackUnitIso (h.resLE (𝒱.inter t) (𝒲.inter s) hWt)).symm ≪≫
        (Scheme.Modules.pullback (h.resLE (𝒱.inter t) (𝒲.inter s) hWt)).mapIso
          ((τ.restrict (𝒱.inter_le t i₀)).symm ≪≫ τ.restrict (𝒱.inter_le t i₁)) ≪≫
        pullbackUnitIso (h.resLE (𝒱.inter t) (𝒲.inter s) hWt) := by
  have hm : h.resLE (𝒱.inter t) (𝒲.inter s) hWt ≫ (𝒱.inter t).ι = (𝒲.inter s).ι ≫ h :=
    Scheme.Hom.resLE_comp_ι _ _
  have ek : ∀ i, (h.resLE (𝒱.inter t) (𝒲.inter s) hWt ≫ Y.homOfLE (𝒱.inter_le t i)) ≫ (𝒱.U (t.1 i)).ι =
      (𝒲.inter s).ι ≫ h := fun i => by
    rw [Category.assoc, Scheme.homOfLE_ι, hm]
  rw [← genRestrict_chart_congr 𝒱 𝓜 τ h₀ ((𝒲.inter s).ι ≫ h)
      (h.resLE (𝒱.inter t) (𝒲.inter s) hWt ≫ Y.homOfLE (𝒱.inter_le t i₀)) _ (ek i₀),
    ← genRestrict_chart_congr 𝒱 𝓜 τ h₁ ((𝒲.inter s).ι ≫ h)
      (h.resLE (𝒱.inter t) (𝒲.inter s) hWt ≫ Y.homOfLE (𝒱.inter_le t i₁)) _ (ek i₁)]
  rw [genRestrict_comp 𝓜 (𝒱.U (t.1 i₀)).ι (𝒱.inter t).ι (Y.homOfLE (𝒱.inter_le t i₀)) (Y.homOfLE_ι _)
      (τ (t.1 i₀)) (h.resLE (𝒱.inter t) (𝒲.inter s) hWt) ((𝒲.inter s).ι ≫ h) hm _ rfl (ek i₀),
    genRestrict_comp 𝓜 (𝒱.U (t.1 i₁)).ι (𝒱.inter t).ι (Y.homOfLE (𝒱.inter_le t i₁)) (Y.homOfLE_ι _)
      (τ (t.1 i₁)) (h.resLE (𝒱.inter t) (𝒲.inter s) hWt) ((𝒲.inter s).ι ≫ h) hm _ rfl (ek i₁),
    ← restrict_eq_genRestrict, ← restrict_eq_genRestrict]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  try rfl

theorem transition_eq_app_transition_sortIdx (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)) (hlt : lam (s.1 0) < lam (s.1 1)) :
    (tauP h 𝒱 𝒲 lam hlam 𝓜 τ).transition s =
      (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
        ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj))) := by
  obtain ⟨ht0, ht1⟩ := (sortIdx_fin_two h 𝒱 𝒲 lam s hinj).1 hlt
  rw [pullbackTrivialization_transition, symm_trans_eq_conj h 𝒱 𝒲 lam hlam 𝓜 τ s (𝒲.sortIdx 𝒱 lam s hinj)
    (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj) 0 1 ht0 ht1]
  exact (unitIsoSection_resLE h (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj) _).symm

theorem transition_mul_app_transition_sortIdx_eq_one (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)) (hlt : lam (s.1 1) < lam (s.1 0)) :
    (tauP h 𝒱 𝒲 lam hlam 𝓜 τ).transition s *
      (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
        ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj))) = 1 := by
  obtain ⟨ht0, ht1⟩ := (sortIdx_fin_two h 𝒱 𝒲 lam s hinj).2 hlt
  rw [pullbackTrivialization_transition, symm_trans_eq_conj h 𝒱 𝒲 lam hlam 𝓜 τ s (𝒲.sortIdx 𝒱 lam s hinj)
    (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj) 1 0 ht1 ht0]
  rw [transition_eq_θ, θ, unitIsoSection_resLE h (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj), ← unitIsoSection_trans]
  exact unitIsoSection_eq_one_of_eq_refl _ _ (conj_trans_conj_eq_refl _ _ _ _)

end main

end RefinementTransition

open UnitAutSectionTransition RefinementTransition in
theorem solution
    {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒱 : Y.OrderedAffineCover) (𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝒱.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w))
    (𝓜 : Y.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj 𝓜),

      (∀ w : 𝒲.ι, τ' w =
        ((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app 𝓜) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) ≫ (𝒱.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app 𝓜) ≪≫
          ((Scheme.Modules.pullbackComp (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) (𝒱.U (lam w)).ι).app 𝓜).symm ≪≫
          (Scheme.Modules.pullback (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))) ∧

      (∀ s : 𝒲.Idx 1, lam (s.1 0) = lam (s.1 1) → τ'.transition s = 1) ∧

      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)), lam (s.1 0) < lam (s.1 1) →
        τ'.transition s =
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj)))) ∧

      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)), lam (s.1 1) < lam (s.1 0) →
        τ'.transition s *
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj))) = 1) := by
  refine ⟨tauP h 𝒱 𝒲 lam hlam 𝓜 τ, fun w => ?_, clause_T0 h 𝒱 𝒲 lam hlam 𝓜 τ,
    transition_eq_app_transition_sortIdx h 𝒱 𝒲 lam hlam 𝓜 τ, transition_mul_app_transition_sortIdx_eq_one h 𝒱 𝒲 lam hlam 𝓜 τ⟩
  apply Iso.ext
  simp only [tauP, jw, genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, pullbackCongr_hom_app_eq, pullbackCongr_inv_app_eq]
end S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

theorem AlgebraicGeometry.Scheme.Modules.CechTrivialisation.exists_refinement_transition_eq
    {X Y : Scheme.{u}} (h : X ⟶ Y) (𝒱 : Y.OrderedAffineCover) (𝒲 : X.OrderedAffineCover) (lam : 𝒲.ι → 𝒱.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒱.U (lam w))
    (𝓜 : Y.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj 𝓜),

      (∀ w : 𝒲.ι, τ' w =
        ((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app 𝓜) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) ≫ (𝒱.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app 𝓜) ≪≫
          ((Scheme.Modules.pullbackComp (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w))) (𝒱.U (lam w)).ι).app 𝓜).symm ≪≫
          (Scheme.Modules.pullback (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X.homOfLE (hlam w) ≫ (h ∣_ 𝒱.U (lam w)))) ∧

      (∀ s : 𝒲.Idx 1, lam (s.1 0) = lam (s.1 1) → τ'.transition s = 1) ∧

      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)), lam (s.1 0) < lam (s.1 1) →
        τ'.transition s =
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj)))) ∧

      (∀ (s : 𝒲.Idx 1) (hinj : Function.Injective (lam ∘ s.1)), lam (s.1 1) < lam (s.1 0) →
        τ'.transition s *
          (X.presheaf.map (homOfLE (𝒲.inter_le_preimage_inter_sortIdx h 𝒱 lam hlam s hinj)).op).hom
            ((h.app (𝒱.inter (𝒲.sortIdx 𝒱 lam s hinj))).hom (τ.transition (𝒲.sortIdx 𝒱 lam s hinj))) = 1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_refinement_transition_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry Opposite TopologicalSpace"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom.resLE_comp_ι Scheme.Opens.topIso_inv morphismRestrict_ι Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Hom.appTop Scheme.Opens.topIso_hom Scheme.homOfLE_homOfLE Scheme.Modules.pullbackCongr Scheme.homOfLE_app Scheme.Modules Scheme.Opens Scheme.homOfLE_ι Scheme.Hom.resLE_app_top Scheme.Hom.comp_preimage IsAffineHom Scheme.Hom.appLE Scheme.Modules.pullbackComp Scheme.Modules.pullbackUnitIso Scheme.Modules.unitAutSection Scheme.Modules.CechTrivialisation Scheme.Modules.homEquiv_symm_app_pullbackLocalSection Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Scheme.Modules.pullbackUnitIso_conj_app_top_one_eq_appTop"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Hom.resLE_comp_ι Opens.topIso_inv ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app topIso_hom Modules.Hom topIso Modules.Hom.id_app Modules.Hom.app Hom.appTop Opens.topIso_hom homOfLE_homOfLE Hom.comp_app Modules.pullbackCongr homOfLE_app Modules Opens homOfLE_ι Hom.resLE_app_top Hom.comp_preimage restrict Hom.appLE PresheafOfModules Modules.pullbackComp OrderedAffineCover Modules.pullbackUnitIso Modules.unitAutSection Modules.CechTrivialisation Modules.homEquiv_symm_app_pullbackLocalSection Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Modules.pullbackUnitIso_conj_app_top_one_eq_appTop"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pseudofunctor pullback presheaf Hom.comp_app Hom pseudofunctor_associativity Hom.id_app Hom.app pullbackCongr pullbackPushforwardAdjunction restrict map_smul pullbackComp pullbackUnitIso unitAutSection CechTrivialisation CechTrivialisation.comap pullbackLocalSection pullbackLocalSection_app homEquiv_symm_app_pullbackLocalSection pullbackComp_hom_app_comp_pullbackUnitIso_hom pullbackUnitIso_conj_app_top_one_eq_appTop"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {Y : Scheme.{u}}

noncomputable def unitEndApp (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : (W : Scheme.{u}).presheaf.obj (op ⊤) :=
  (e.hom.val.app (op ⊤)).hom x

theorem unitAutSection_eq (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e = W.topIso.hom.hom (unitEndApp W e 1) := rfl

theorem unitEndApp_mul (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x y : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W e (x * y) = x * unitEndApp W e y :=
  ((e.hom.val.app (op ⊤)).hom).map_smul (show ((W : Scheme.{u}).ringCatSheaf.val.obj (op ⊤)) from x) y

theorem unitEndApp_trans (W : Y.Opens)
    (e e' : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W (e ≪≫ e') x = unitEndApp W e' (unitEndApp W e x) := by
  simp only [unitEndApp, Iso.trans_hom, SheafOfModules.comp_val, PresheafOfModules.comp_app]
  rfl

theorem unitEndApp_refl (W : Y.Opens) (x : (W : Scheme.{u}).presheaf.obj (op ⊤)) : unitEndApp W (Iso.refl _) x = x := by
  simp only [unitEndApp, Iso.refl_hom, SheafOfModules.id_val, PresheafOfModules.id_app]
  rfl

theorem unitAutSection_trans (W : Y.Opens)
    (e e' : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W (e ≪≫ e') = unitAutSection W e * unitAutSection W e' := by
  rw [unitAutSection_eq, unitAutSection_eq, unitAutSection_eq, ← map_mul, unitEndApp_trans, ← unitEndApp_mul, mul_one]

theorem unitAutSection_refl (W : Y.Opens) :
    unitAutSection W (Iso.refl _) = 1 := by
  rw [unitAutSection_eq, unitEndApp_refl, map_one]

theorem unitAutSection_symm_mul (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e.symm * unitAutSection W e = 1 := by
  rw [← unitAutSection_trans, Iso.symm_self_id, unitAutSection_refl]

theorem unitAutSection_mul_symm (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W e * unitAutSection W e.symm = 1 := by
  rw [← unitAutSection_trans, Iso.self_symm_id, unitAutSection_refl]

theorem isUnit_unitAutSection (W : Y.Opens)
    (e : SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    IsUnit (unitAutSection W e) :=
  ⟨⟨_, _, unitAutSection_mul_symm W e, unitAutSection_symm_mul W e⟩, rfl⟩

end AlgebraicGeometry.Scheme.Modules

namespace UnitAutSectionTransition

section coh

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules"

variable {T' T A' : Scheme.{u}}

lemma pullbackCongr_hom_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).hom.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma pullbackCongr_inv_app_eq {q q' : T ⟶ A'} (H : q = q') (N : A'.Modules) :
    (pullbackCongr H).inv.app N = eqToHom (by rw [H]) := by
  subst H; simp [pullbackCongr]

lemma assoc_app {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) ≫
      (pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj N) ≫ (pullbackComp (f ≫ g) h).hom.app N =
    (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) := by
  have := NatTrans.congr_app (pseudofunctor_associativity f g h) N
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    eqToHom_app] at this
  erw [Category.id_comp] at this
  exact (Iso.inv_comp_eq ((pullbackComp f (g ≫ h)).app N)).1 this

lemma assoc_app'' {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A') (N : A'.Modules) :
    (Scheme.Modules.pullback f).map ((pullbackComp g h).inv.app N) =
      (pullbackComp f (g ≫ h)).hom.app N ≫ eqToHom (by rw [Category.assoc]) ≫ (pullbackComp (f ≫ g) h).inv.app N ≫
        (pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj N) := by
  have h1 := assoc_app f g h N
  let α : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) :=
    (Scheme.Modules.pullback f).mapIso ((pullbackComp g h).app N)
  let β : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj N)) ≅
      (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) :=
    (pullbackComp f g).app ((Scheme.Modules.pullback h).obj N)
  let γ : (Scheme.Modules.pullback (f ≫ g)).obj ((Scheme.Modules.pullback h).obj N) ≅
      (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N := (pullbackComp (f ≫ g) h).app N
  let δ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback (g ≫ h)).obj N) ≅
      (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N := (pullbackComp f (g ≫ h)).app N
  let η : (Scheme.Modules.pullback (f ≫ g ≫ h)).obj N ≅ (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj N :=
    eqToIso (by rw [Category.assoc])
  have h2 : α.symm ≪≫ β ≪≫ γ = δ ≪≫ η := Iso.ext h1
  have h3 : α.symm = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by
    calc α.symm = (α.symm ≪≫ β ≪≫ γ) ≪≫ (γ.symm ≪≫ β.symm) := by simp
      _ = (δ ≪≫ η) ≪≫ (γ.symm ≪≫ β.symm) := by rw [h2]
      _ = δ ≪≫ η ≪≫ γ.symm ≪≫ β.symm := by simp
  have h4 := congrArg Iso.hom h3
  simpa [α, β, γ, δ, η, eqToIso] using h4

lemma comp_congr_right (f : T' ⟶ T) {g g' : T ⟶ A'} (H : g = g') (N : A'.Modules) :
    (pullbackComp f g).inv.app N ≫ eqToHom (by rw [H]) ≫ (pullbackComp f g').hom.app N =
      eqToHom (by rw [H]) := by
  subst H; simpa using (pullbackComp f g).inv_hom_id_app N

lemma comp_congr_left {f f' : T' ⟶ T} (H : f = f') (g : T ⟶ A') (N : A'.Modules) :
    (pullbackComp f g).inv.app N ≫
        eqToHom (show (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N) =
          (Scheme.Modules.pullback f').obj ((Scheme.Modules.pullback g).obj N) by rw [H]) =
      eqToHom (by rw [H]) ≫ (pullbackComp f' g).inv.app N := by
  subst H; simp

lemma congr_unit {f f' : T' ⟶ T} (H : f = f') :
    (pullbackCongr H).hom.app (SheafOfModules.unit T.ringCatSheaf) ≫ (pullbackUnitIso f').hom =
      (pullbackUnitIso f).hom := by
  subst H; simp [pullbackCongr]

lemma congr_nat {f f' : T' ⟶ T} (H : f = f') {M N : T.Modules} (φ : M ⟶ N) :
    (pullbackCongr H).hom.app M ≫ (Scheme.Modules.pullback f').map φ =
      (Scheme.Modules.pullback f).map φ ≫ (pullbackCongr H).hom.app N := by
  subst H; simp [pullbackCongr]

end coh

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules"

section conj
variable {X Z : Scheme.{u}} (φ : X ⟶ Z)

def toU (U : Z.Opens) (g : Z.presheaf.obj (op U)) :
    Γ((SheafOfModules.unit Z.ringCatSheaf : Z.Modules), U) := g

theorem pullbackUnitIso_hom_app_pullbackLocalSection (U : Z.Opens) (g : Z.presheaf.obj (op U)) :
    (pullbackUnitIso φ).hom.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ (toU U g)) =
      toU (φ ⁻¹ᵁ U) ((φ.app U).hom g) := by
  have h1 : (pullbackUnitIso φ).hom =
      ((pullbackPushforwardAdjunction φ).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit φ.toRingCatSheafHom) := rfl
  rw [h1, Scheme.Modules.homEquiv_symm_app_pullbackLocalSection]
  rfl

theorem pullbackUnitIso_inv_app_one (U : Z.Opens) :
    (pullbackUnitIso φ).inv.app (φ ⁻¹ᵁ U) (toU (φ ⁻¹ᵁ U) 1) = pullbackLocalSection φ (toU U 1) := by
  have h := pullbackUnitIso_hom_app_pullbackLocalSection φ U 1
  rw [map_one] at h
  rw [← h, ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id, Scheme.Modules.Hom.id_app,
    CategoryTheory.id_apply]

end conj

variable {Y : Scheme.{u}}

noncomputable def unitIsoSection (W : Y.Opens)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) : Γ(Y, W) :=
  unitAutSection W E

section UnitAutSectionModules
variable (W : Y.Opens)
  (E E' : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
    (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf))

theorem unitIsoSection_trans : unitIsoSection W (E ≪≫ E') = unitIsoSection W E * unitIsoSection W E' := unitAutSection_trans W E E'

theorem isUnit_unitIsoSection : IsUnit (unitIsoSection W E) := isUnit_unitAutSection W E

theorem unitIsoSection_eq : unitIsoSection W E = W.topIso.hom.hom (unitEndApp W E 1) := rfl

end UnitAutSectionModules

lemma presheaf_map_op_apply_eq {U V : Y.Opens} (f g : U ⟶ V) (x : Y.presheaf.obj (op V)) :
    (Y.presheaf.map f.op).hom x = (Y.presheaf.map g.op).hom x := by
  rw [Subsingleton.elim f g]

lemma presheaf_comp_apply_eq {U V V' W : Y.Opens} (f : V ⟶ U) (g : W ⟶ V) (f' : V' ⟶ U) (g' : W ⟶ V')
    (x : Y.presheaf.obj (op U)) :
    (Y.presheaf.map f.op ≫ Y.presheaf.map g.op).hom x = (Y.presheaf.map f'.op ≫ Y.presheaf.map g'.op).hom x := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Subsingleton.elim (g ≫ f) (g' ≫ f')]

theorem unitAutSection_conj {W W' : Y.Opens} (h' : W' ≤ W)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) :
    unitIsoSection W' ((pullbackUnitIso (Y.homOfLE h')).symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE h')).mapIso E ≪≫ pullbackUnitIso (Y.homOfLE h')) =
      (Y.presheaf.map (homOfLE h').op).hom (unitIsoSection W E) := by

  have step : unitEndApp W' (show @Iso ((W' : Scheme.{u}).Modules) _ _ _ from
      (pullbackUnitIso (Y.homOfLE h')).symm ≪≫
      (Scheme.Modules.pullback (Y.homOfLE h')).mapIso E ≪≫ pullbackUnitIso (Y.homOfLE h')) 1 =
      ((Y.homOfLE h').appTop).hom (unitEndApp W E 1) := by
    change ((pullbackUnitIso (Y.homOfLE h')).inv ≫ (Scheme.Modules.pullback (Y.homOfLE h')).map E.hom ≫
        (pullbackUnitIso (Y.homOfLE h')).hom).app ((Y.homOfLE h') ⁻¹ᵁ ⊤) (toU ((Y.homOfLE h') ⁻¹ᵁ ⊤) 1) =
      toU ((Y.homOfLE h') ⁻¹ᵁ ⊤) (((Y.homOfLE h').app ⊤).hom (Scheme.Modules.Hom.app E.hom ⊤ (toU ⊤ 1)))
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
      CategoryTheory.comp_apply, pullbackUnitIso_inv_app_one, ← pullbackLocalSection_app]
    exact pullbackUnitIso_hom_app_pullbackLocalSection (Y.homOfLE h') ⊤ _
  rw [unitIsoSection_eq, unitIsoSection_eq, step]

  simp only [Scheme.Hom.appTop, Scheme.homOfLE_app, Scheme.Opens.topIso_hom, ← CategoryTheory.comp_apply]
  exact presheaf_comp_apply_eq _ _ _ _ _

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules"

section G
variable {Y V B : Scheme.{u}} (𝓜 : Y.Modules)

noncomputable def genRestrict (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    (Scheme.Modules.pullback j).obj 𝓜 ≅ SheafOfModules.unit B.ringCatSheaf :=
  ((pullbackCongr e).app 𝓜).symm ≪≫ ((pullbackComp k ι).app 𝓜).symm ≪≫
    (Scheme.Modules.pullback k).mapIso τ ≪≫ pullbackUnitIso k

theorem genRestrict_comp (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf)
    {B' : Scheme.{u}} (q : B' ⟶ B) (j' : B' ⟶ Y) (e' : q ≫ j = j') (k' : B' ⟶ V) (Hk : q ≫ k = k')
    (e'' : k' ≫ ι = j') :
    genRestrict 𝓜 ι j' k' e'' τ =
      ((pullbackComp q j).app 𝓜 ≪≫ (pullbackCongr e').app 𝓜).symm ≪≫
        (Scheme.Modules.pullback q).mapIso (genRestrict 𝓜 ι j k e τ) ≪≫ pullbackUnitIso q := by
  subst e e' Hk
  have natinv := (pullbackComp q k).inv.naturality τ.hom
  simp only [Functor.comp_map] at natinv
  have u := Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom q k
  apply Iso.ext
  simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, pullbackCongr_inv_app_eq, eqToHom_refl, Category.id_comp]
  simp only [Functor.comp_obj, Category.assoc]
  erw [assoc_app'' q k ι 𝓜]
  simp only [Functor.comp_obj, Category.assoc]
  erw [← reassoc_of% natinv]
  erw [← u]
  erw [Iso.inv_hom_id_app_assoc]
  erw [Iso.inv_hom_id_app_assoc]

end G

end UnitAutSectionTransition

namespace UnitAutSectionTransition
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules"

section isoAlgebra
variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

lemma conj_symm_trans_conj {M : C} {N U : D} {I : C} (κ : F.obj M ≅ N) (ε : F.obj I ≅ U) (Ra Rb : M ≅ I) :
    (κ.symm ≪≫ F.mapIso Ra ≪≫ ε).symm ≪≫ (κ.symm ≪≫ F.mapIso Rb ≪≫ ε) =
      ε.symm ≪≫ F.mapIso (Ra.symm ≪≫ Rb) ≪≫ ε := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

lemma symm_trans_trans_symm_trans {M I : C} (Ra Rb Rc : M ≅ I) :
    (Ra.symm ≪≫ Rb) ≪≫ (Rb.symm ≪≫ Rc) = Ra.symm ≪≫ Rc := by
  simp

end isoAlgebra

variable {Y : Scheme.{u}}

variable {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules} (τ : CechTrivialisation 𝒱 𝓜)

theorem restrict_eq_genRestrict {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    τ.restrict h = genRestrict 𝓜 (𝒱.U a).ι W.ι (Y.homOfLE h) (Y.homOfLE_ι h) (τ a) := rfl

noncomputable def κiso (𝓜 : Y.Modules) {W W' : Y.Opens} (h' : W' ≤ W) :
    (Scheme.Modules.pullback (Y.homOfLE h')).obj ((Scheme.Modules.pullback W.ι).obj 𝓜) ≅
      (Scheme.Modules.pullback W'.ι).obj 𝓜 :=
  (pullbackComp (Y.homOfLE h') W.ι).app 𝓜 ≪≫ (pullbackCongr (Y.homOfLE_ι h')).app 𝓜

theorem restrict_trans {a : 𝒱.ι} {W W' : Y.Opens} (h : W ≤ 𝒱.U a) (h' : W' ≤ W) :
    τ.restrict (h'.trans h) =
      (κiso 𝓜 h').symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE h')).mapIso (τ.restrict h) ≪≫ pullbackUnitIso (Y.homOfLE h') := by
  rw [restrict_eq_genRestrict, restrict_eq_genRestrict]
  exact genRestrict_comp 𝓜 (𝒱.U a).ι W.ι (Y.homOfLE h) (Y.homOfLE_ι h) (τ a) (Y.homOfLE h') W'.ι
    (Y.homOfLE_ι h') (Y.homOfLE (h'.trans h)) (Scheme.homOfLE_homOfLE Y h' h) (Y.homOfLE_ι (h'.trans h))

noncomputable def θ (W : Y.Opens) (a b : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) : Γ(Y, W) :=
  unitIsoSection W ((τ.restrict ha).symm ≪≫ τ.restrict hb)

theorem transition_eq_θ (s : 𝒱.Idx 1) :
    τ.transition s = θ τ (𝒱.inter s) (s.1 0) (s.1 1) (𝒱.inter_le s 0) (𝒱.inter_le s 1) := rfl

theorem θ_res {W W' : Y.Opens} (h' : W' ≤ W) (a b : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) :
    (Y.presheaf.map (homOfLE h').op).hom (θ τ W a b ha hb) = θ τ W' a b (h'.trans ha) (h'.trans hb) := by
  rw [θ, θ, restrict_trans τ ha h', restrict_trans τ hb h', conj_symm_trans_conj, unitAutSection_conj]

theorem θ_mul (W : Y.Opens) (a b c : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb hb' : W ≤ 𝒱.U b) (hc : W ≤ 𝒱.U c) :
    θ τ W a b ha hb * θ τ W b c hb' hc = θ τ W a c ha hc := by
  rw [θ, θ, θ, show τ.restrict hb' = τ.restrict hb from rfl, ← unitIsoSection_trans, symm_trans_trans_symm_trans]

theorem isUnit_transition (s : 𝒱.Idx 1) : IsUnit (τ.transition s) := by
  rw [transition_eq_θ]; exact isUnit_unitIsoSection _ _

theorem cocycle (r : 𝒱.Idx 2) :
    (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 2)).op).hom (τ.transition (𝒱.face r 2)) *
        (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 0)).op).hom (τ.transition (𝒱.face r 0)) =
      (Y.presheaf.map (homOfLE (𝒱.inter_le_inter_face r 1)).op).hom (τ.transition (𝒱.face r 1)) := by
  rw [transition_eq_θ, transition_eq_θ, transition_eq_θ, θ_res, θ_res, θ_res]
  exact θ_mul τ (𝒱.inter r) (r.1 0) (r.1 1) (r.1 2) _ _ _ _

end UnitAutSectionTransition

namespace RefinementRestriction
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.UnitAutSectionTransition"

section generic
variable {Y Y' : Scheme.{u}} (𝓜 : Y.Modules) (h : Y' ⟶ Y)

theorem genRestrict_congr_k {V B : Scheme.{u}} (ι : V ⟶ Y) (j : B ⟶ Y) {k k' : B ⟶ V} (H : k = k')
    (e : k ≫ ι = j) (e' : k' ≫ ι = j)
    (τc : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    genRestrict 𝓜 ι j k e τc = genRestrict 𝓜 ι j k' e' τc := by
  subst H; rfl

set_option backward.isDefEq.respectTransparency false in

theorem genRestrict_precomp {V V' B : Scheme.{u}} (ι : V ⟶ Y) (ι' : V' ⟶ Y') (k₁ : V' ⟶ V)
    (e₁ : k₁ ≫ ι = ι' ≫ h)
    (τc : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf)
    (j : B ⟶ Y') (k₂ : B ⟶ V') (e₂ : k₂ ≫ ι' = j) (e₃ : (k₂ ≫ k₁) ≫ ι = j ≫ h) :
    genRestrict ((Scheme.Modules.pullback h).obj 𝓜) ι' j k₂ e₂
        ((pullbackComp ι' h).app 𝓜 ≪≫ genRestrict 𝓜 ι (ι' ≫ h) k₁ e₁ τc) =
      (pullbackComp j h).app 𝓜 ≪≫ genRestrict 𝓜 ι (j ≫ h) (k₂ ≫ k₁) e₃ τc := by
  subst e₂
  have key := genRestrict_comp 𝓜 ι (ι' ≫ h) k₁ e₁ τc k₂ ((k₂ ≫ ι') ≫ h) (by rw [Category.assoc]) (k₂ ≫ k₁)
    rfl e₃
  rw [key]
  have A := assoc_app k₂ ι' h 𝓜

  have h4 : (pullbackComp k₂ ι').inv.app ((Scheme.Modules.pullback h).obj 𝓜) ≫
      (Scheme.Modules.pullback k₂).map ((pullbackComp ι' h).hom.app 𝓜) =
      (pullbackComp (k₂ ≫ ι') h).hom.app 𝓜 ≫
        eqToHom (show (Scheme.Modules.pullback ((k₂ ≫ ι') ≫ h)).obj 𝓜 = (Scheme.Modules.pullback (k₂ ≫ ι' ≫ h)).obj 𝓜
          by rw [Category.assoc]) ≫
        (pullbackComp k₂ (ι' ≫ h)).inv.app 𝓜 := by
    erw [← cancel_epi ((pullbackComp k₂ ι').hom.app ((Scheme.Modules.pullback h).obj 𝓜)),
      Iso.hom_inv_id_app_assoc]
    erw [← cancel_epi ((Scheme.Modules.pullback k₂).map ((pullbackComp ι' h).inv.app 𝓜)), ← Functor.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    erw [reassoc_of% A]
    simp [eqToHom_trans]
  apply Iso.ext
  simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, pullbackCongr_inv_app_eq,
    eqToHom_refl, Category.id_comp, Category.assoc]
  erw [reassoc_of% h4]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

end generic

section comapAsGen
variable {Y Y' : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules} (τ : CechTrivialisation 𝒱 𝓜)
  (h : Y' ⟶ Y) [IsAffineHom h]

theorem comap_eq_genRestrict (c : 𝒱.ι) :
    τ.comap h c = (pullbackComp (h ⁻¹ᵁ 𝒱.U c).ι h).app 𝓜 ≪≫
      genRestrict 𝓜 (𝒱.U c).ι ((h ⁻¹ᵁ 𝒱.U c).ι ≫ h) (h ∣_ 𝒱.U c) (morphismRestrict_ι h (𝒱.U c)) (τ c) := by
  apply Iso.ext
  simp only [CechTrivialisation.comap, genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, pullbackCongr_hom_app_eq, pullbackCongr_inv_app_eq]
  rfl

end comapAsGen

end RefinementRestriction

namespace UnitAutSectionRefinement
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.UnitAutSectionTransition FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.RefinementRestriction"

section generic
variable {Y V B : Scheme.{u}} (𝓜 : Y.Modules)

theorem pullbackComp_trans_genRestrict_rfl (ι : V ⟶ Y) (k : B ⟶ V)
    (τc : (Scheme.Modules.pullback ι).obj 𝓜 ≅ SheafOfModules.unit V.ringCatSheaf) :
    (pullbackComp k ι).app 𝓜 ≪≫ genRestrict 𝓜 ι (k ≫ ι) k rfl τc =
      (Scheme.Modules.pullback k).mapIso τc ≪≫ pullbackUnitIso k := by
  apply Iso.ext
  simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    pullbackCongr_inv_app_eq, eqToHom_refl, Category.id_comp]
  exact (pullbackComp k ι).hom_inv_id_app_assoc _ _

lemma trans_symm_trans_trans {C : Type*} [Category C] {P Q R : C} (c : P ≅ Q) (G₁ G₂ : Q ≅ R) :
    (c ≪≫ G₁).symm ≪≫ (c ≪≫ G₂) = G₁.symm ≪≫ G₂ := by
  apply Iso.ext; simp

end generic

section lemmaB
variable {Y Y' : Scheme.{u}} (h : Y' ⟶ Y)

theorem appLE_unitIsoSection {W : Y.Opens} {W' : Y'.Opens} (hle : W' ≤ h ⁻¹ᵁ W)
    (E : @Iso ((W : Scheme.{u}).Modules) _ (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)
      (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf)) :
    (h.appLE W W' hle).hom (unitIsoSection W E) =
      unitIsoSection W' ((pullbackUnitIso (h.resLE W W' hle)).symm ≪≫
        (Scheme.Modules.pullback (h.resLE W W' hle)).mapIso E ≪≫ pullbackUnitIso (h.resLE W W' hle)) := by
  have step := AlgebraicGeometry.Scheme.Modules.pullbackUnitIso_conj_app_top_one_eq_appTop (h.resLE W W' hle) E
  rw [unitIsoSection_eq, unitIsoSection_eq]
  change _ = W'.topIso.hom.hom (((show SheafOfModules.unit (W' : Scheme.{u}).ringCatSheaf ≅
      SheafOfModules.unit (W' : Scheme.{u}).ringCatSheaf from
      (pullbackUnitIso (h.resLE W W' hle)).symm ≪≫
        (Scheme.Modules.pullback (h.resLE W W' hle)).mapIso E ≪≫ pullbackUnitIso (h.resLE W W' hle)).hom.val.app
          (op ⊤)).hom (1 : (W' : Scheme.{u}).presheaf.obj (op ⊤)))
  erw [step]
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv,
    Scheme.Hom.appLE, ← CategoryTheory.comp_apply]
  have key : ∀ {U U' : Y'.Opens} (a : U' ⟶ U) (b : U ⟶ U') (z : Y'.presheaf.obj (op U)),
      (Y'.presheaf.map b.op).hom ((Y'.presheaf.map a.op).hom z) = z := by
    intro U U' a b z
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (b ≫ a) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  simp only [Category.assoc, CategoryTheory.comp_apply]
  erw [key]
  rfl

end lemmaB

theorem core {X X' X₀ X₀' : Scheme.{u}}
    (g : X₀ ⟶ X) (g' : X₀' ⟶ X') (h : X' ⟶ X) (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (M : X.Modules) (U : X.Opens) (Ww : X'.Opens) (U' : X₀.Opens) (W' : X₀'.Opens)
    (gU : (U' : Scheme.{u}) ⟶ (U : Scheme.{u})) (egU : gU ≫ U.ι = U'.ι ≫ g)
    (gW : (W' : Scheme.{u}) ⟶ (Ww : Scheme.{u})) (egW : gW ≫ Ww.ι = W'.ι ≫ g')
    (r : (Ww : Scheme.{u}) ⟶ (U : Scheme.{u})) (e₁ : r ≫ U.ι = Ww.ι ≫ h)
    (hle : W' ≤ h₀ ⁻¹ᵁ U')
    (τa : (Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (TW : (Scheme.Modules.pullback W'.ι).obj ((Scheme.Modules.pullback g').obj ((Scheme.Modules.pullback h).obj M)) ≅
      SheafOfModules.unit (W' : Scheme.{u}).ringCatSheaf)
    (hTW : TW = (pullbackComp W'.ι g').app ((Scheme.Modules.pullback h).obj M) ≪≫
      genRestrict ((Scheme.Modules.pullback h).obj M) Ww.ι (W'.ι ≫ g') gW egW
        ((pullbackComp Ww.ι h).app M ≪≫ genRestrict M U.ι (Ww.ι ≫ h) r e₁ τa))
    (TU : (Scheme.Modules.pullback U'.ι).obj ((Scheme.Modules.pullback g).obj M) ≅
      SheafOfModules.unit (U' : Scheme.{u}).ringCatSheaf)
    (hTU : TU = (pullbackComp U'.ι g).app M ≪≫ genRestrict M U.ι (U'.ι ≫ g) gU egU τa) :
    unitIsoSection W' (TW.symm ≪≫ ((Scheme.Modules.pullback W'.ι).mapIso
        ((pullbackComp g' h).app M ≪≫ (pullbackCongr hh₀.symm).app M ≪≫ ((pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫ pullbackUnitIso h₀) ≪≫ pullbackUnitIso W'.ι)) =
      (h₀.appLE U' W' hle).hom (unitIsoSection U' (TU.symm ≪≫
        ((Scheme.Modules.pullback U'.ι).mapIso φ₀ ≪≫ pullbackUnitIso U'.ι))) := by
  subst hTW hTU
  have Hp : h₀.resLE U' W' hle ≫ U'.ι = W'.ι ≫ h₀ := Scheme.Hom.resLE_comp_ι h₀ hle
  have e' : h₀.resLE U' W' hle ≫ (U'.ι ≫ g) = (W'.ι ≫ g') ≫ h := by
    rw [← Category.assoc, Hp, Category.assoc, hh₀, Category.assoc]
  have Hk1 : h₀.resLE U' W' hle ≫ gU = gW ≫ r := by
    rw [← cancel_mono U.ι]
    simp only [Category.assoc]
    rw [egU, e₁, reassoc_of% Hp, reassoc_of% egW, hh₀]
  have e₃ : (gW ≫ r) ≫ U.ι = (W'.ι ≫ g') ≫ h := by rw [Category.assoc, e₁, ← Category.assoc, egW]
  have e₃' : (W'.ι ≫ h₀) ≫ g = (W'.ι ≫ g') ≫ h := by rw [Category.assoc, hh₀, Category.assoc]
  have hΦ : ((pullbackComp g' h).app M ≪≫ (pullbackCongr hh₀.symm).app M ≪≫ ((pullbackComp h₀ g).app M).symm ≪≫
        (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫ pullbackUnitIso h₀) =
      (pullbackComp g' h).app M ≪≫ genRestrict M g (g' ≫ h) h₀ hh₀ φ₀ := by
    apply Iso.ext
    simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
      pullbackCongr_hom_app_eq, pullbackCongr_inv_app_eq]

  rw [genRestrict_precomp M h U.ι Ww.ι r e₁ τa (W'.ι ≫ g') gW egW e₃]
  rw [← pullbackComp_trans_genRestrict_rfl M g U'.ι φ₀]
  erw [hΦ]
  erw [← pullbackComp_trans_genRestrict_rfl ((Scheme.Modules.pullback h).obj M) g' W'.ι]
  erw [genRestrict_precomp M h g g' h₀ hh₀ φ₀ (W'.ι ≫ g') W'.ι rfl e₃']
  dsimp only [Functor.comp_obj]
  simp only [trans_symm_trans_trans]

  rw [genRestrict_comp M U.ι (U'.ι ≫ g) gU egU τa (h₀.resLE U' W' hle) ((W'.ι ≫ g') ≫ h) e' (gW ≫ r) Hk1 e₃]
  rw [genRestrict_comp M g (U'.ι ≫ g) U'.ι rfl φ₀ (h₀.resLE U' W' hle) ((W'.ι ≫ g') ≫ h) e' (W'.ι ≫ h₀) Hp e₃']
  try dsimp only [Functor.comp_obj]
  simp only [conj_symm_trans_conj]
  exact (appLE_unitIsoSection h₀ hle _).symm

end UnitAutSectionRefinement

open _root_.AlgebraicGeometry.Scheme.Modules _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.AlgebraicGeometry.Scheme.Modules UnitAutSectionTransition RefinementRestriction UnitAutSectionRefinement in
theorem solution
    {X X' X₀ X₀' : Scheme.{u}}
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (h : X' ⟶ X) (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj M))
    (w : 𝒲.ι) (hτ' : τ' w = (((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) ≫ (𝒰.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app M) ≪≫
          ((Scheme.Modules.pullbackComp (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) (𝒰.U (lam w)).ι).app M).symm ≪≫
          (Scheme.Modules.pullback (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))))
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf) :
    Scheme.Modules.unitAutSection ((𝒲.comap g').U w)
        ((τ'.comap g' w).symm ≪≫
          ((Scheme.Modules.pullback ((𝒲.comap g').U w).ι).mapIso (((Scheme.Modules.pullbackComp g' h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀) ≪≫
            Scheme.Modules.pullbackUnitIso ((𝒲.comap g').U w).ι)) =
      (h₀.appLE ((𝒰.comap g).U (lam w)) ((𝒲.comap g').U w)
          (show g' ⁻¹ᵁ 𝒲.U w ≤ h₀ ⁻¹ᵁ (g ⁻¹ᵁ 𝒰.U (lam w)) by
            rw [← Scheme.Hom.comp_preimage, hh₀, Scheme.Hom.comp_preimage]
            exact fun p hp => hlam w hp)).hom
        (Scheme.Modules.unitAutSection ((𝒰.comap g).U (lam w))
          ((τ.comap g (lam w)).symm ≪≫
            ((Scheme.Modules.pullback ((𝒰.comap g).U (lam w)).ι).mapIso φ₀ ≪≫
              Scheme.Modules.pullbackUnitIso ((𝒰.comap g).U (lam w)).ι))) := by
  have e₁ : (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) ≫ (𝒰.U (lam w)).ι = (𝒲.U w).ι ≫ h := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hτ'w : τ' w = (pullbackComp (𝒲.U w).ι h).app M ≪≫
      genRestrict M (𝒰.U (lam w)).ι ((𝒲.U w).ι ≫ h) (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) e₁ (τ (lam w)) := by
    rw [hτ']
    apply Iso.ext
    simp only [genRestrict, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
      pullbackCongr_hom_app_eq, pullbackCongr_inv_app_eq]
  exact core g g' h h₀ hh₀ M (𝒰.U (lam w)) (𝒲.U w) ((𝒰.comap g).U (lam w)) ((𝒲.comap g').U w)
    (g ∣_ 𝒰.U (lam w)) (morphismRestrict_ι g (𝒰.U (lam w))) (g' ∣_ 𝒲.U w) (morphismRestrict_ι g' (𝒲.U w))
    (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) e₁ _ (τ (lam w)) φ₀
    (τ'.comap g' w) (by rw [comap_eq_genRestrict τ' g' w, hτ'w]; rfl) (τ.comap g (lam w)) (comap_eq_genRestrict τ g (lam w))
end S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

theorem AlgebraicGeometry.Scheme.Modules.unitAutSection_comap_refinement_eq_appLE
    {X X' X₀ X₀' : Scheme.{u}}
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (h : X' ⟶ X) (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (τ' : Scheme.Modules.CechTrivialisation 𝒲 ((Scheme.Modules.pullback h).obj M))
    (w : 𝒲.ι) (hτ' : τ' w = (((Scheme.Modules.pullbackComp (𝒲.U w).ι h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr
              (show (𝒲.U w).ι ≫ h = (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) ≫ (𝒰.U (lam w)).ι by
                rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι])).app M) ≪≫
          ((Scheme.Modules.pullbackComp (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w))) (𝒰.U (lam w)).ι).app M).symm ≪≫
          (Scheme.Modules.pullback (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))).mapIso (τ (lam w)) ≪≫
          Scheme.Modules.pullbackUnitIso (X'.homOfLE (hlam w) ≫ (h ∣_ 𝒰.U (lam w)))))
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf) :
    Scheme.Modules.unitAutSection ((𝒲.comap g').U w)
        ((τ'.comap g' w).symm ≪≫
          ((Scheme.Modules.pullback ((𝒲.comap g').U w).ι).mapIso (((Scheme.Modules.pullbackComp g' h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀) ≪≫
            Scheme.Modules.pullbackUnitIso ((𝒲.comap g').U w).ι)) =
      (h₀.appLE ((𝒰.comap g).U (lam w)) ((𝒲.comap g').U w)
          (show g' ⁻¹ᵁ 𝒲.U w ≤ h₀ ⁻¹ᵁ (g ⁻¹ᵁ 𝒰.U (lam w)) by
            rw [← Scheme.Hom.comp_preimage, hh₀, Scheme.Hom.comp_preimage]
            exact fun p hp => hlam w hp)).hom
        (Scheme.Modules.unitAutSection ((𝒰.comap g).U (lam w))
          ((τ.comap g (lam w)).symm ≪≫
            ((Scheme.Modules.pullback ((𝒰.comap g).U (lam w)).ι).mapIso φ₀ ≪≫
              Scheme.Modules.pullbackUnitIso ((𝒰.comap g).U (lam w)).ι))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_unitAutSection_comap_refinement_eq_appLE.solution
end
section
namespace FermatProofs.FibreReadingPullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
p2m_open "AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

theorem solution
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) (i' : Xk' ⟶ X')
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U)
    (U' : X'.Opens) (hU' : U' ≤ h ⁻¹ᵁ U) (W' : Xk'.Opens) (hW' : W' ≤ i' ⁻¹ᵁ U') (hWk : W' ≤ hk ⁻¹ᵁ W)
    (δ : Γ(X, U)) (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').obj W')
    (hw' : ∀ ξ : Module.Dual k V, w' ξ = (hk.appLE W W' hWk).hom (w ξ))
    (hw : IsFibreReading V ι f fk i U W hW δ w) :
    IsFibreReading V ι f' fk' i' U' W' hW' ((h.appLE U U' hU').hom δ) w' := by
  classical
  letI algU : Algebra B₁ Γ(X, U) := algebraOfHom f U
  letI algU' : Algebra B₁ Γ(X', U') := algebraOfHom f' U'
  letI algW : Algebra k Γ(Xk, W) := algebraOfHom fk W
  letI algW' : Algebra k Γ(Xk', W') := algebraOfHom fk' W'

  have hcompat : ∀ b : B₁, (h.appLE U U' hU').hom (algebraMap B₁ Γ(X, U) b) = algebraMap B₁ Γ(X', U') b := by
    intro b
    show (h.appLE U U' hU').hom ((f.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv.hom b)) =
      (f'.appLE ⊤ U' le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv.hom b)
    have := congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv.hom b))
      (Scheme.Hom.appLE_comp_appLE h f ⊤ U U' le_top hU')
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [this]
    subst hh
    rfl

  have hkcompat : ∀ c : k, (hk.appLE W W' hWk).hom (algebraMap k Γ(Xk, W) c) = algebraMap k Γ(Xk', W') c := by
    intro c
    show (hk.appLE W W' hWk).hom ((fk.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
      (fk'.appLE ⊤ W' le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
    have := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
      (Scheme.Hom.appLE_comp_appLE hk fk ⊤ W W' le_top hWk)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [this]
    subst hfk
    rfl
  have hsq : ∀ s : Γ(X, U), (hk.appLE W W' hWk).hom ((Xk.presheaf.map (homOfLE hW).op).hom ((i.app U).hom s)) =
      (Xk'.presheaf.map (homOfLE hW').op).hom ((i'.app U').hom ((h.appLE U U' hU').hom s)) := by
    intro s

    have e1 : (Xk.presheaf.map (homOfLE hW).op).hom ((i.app U).hom s) = (i.appLE U W hW).hom s := rfl
    have e2 : (Xk'.presheaf.map (homOfLE hW').op).hom ((i'.app U').hom ((h.appLE U U' hU').hom s)) =
        (i'.appLE U' W' hW').hom ((h.appLE U U' hU').hom s) := rfl
    rw [e1, e2]
    have a := congrArg (fun q => q.hom s) (Scheme.Hom.appLE_comp_appLE hk i U W W' hW hWk)
    have b := congrArg (fun q => q.hom s) (Scheme.Hom.appLE_comp_appLE i' h U U' W' hU' hW')
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at a b
    rw [a, b]

    have : ∀ (p q : Xk' ⟶ X) (hpq : p = q) (e₁ : W' ≤ p ⁻¹ᵁ U) (e₂ : W' ≤ q ⁻¹ᵁ U), (p.appLE U W' e₁).hom s = (q.appLE U W' e₂).hom s := by
      intro p q hpq e₁ e₂; subst hpq; rfl
    exact this _ _ hhk _ _

  obtain ⟨n, v, s, hδ, hwξ⟩ := hw
  refine ⟨n, v, fun j => (h.appLE U U' hU').hom (s j), ?_, ?_⟩
  · rw [← hδ, map_sum]
    simp only [map_mul, hcompat]
  · intro ξ
    rw [hw' ξ, hwξ ξ]
    change (hk.appLE W W' hWk).hom (∑ j, algebraMap k (Xk.presheaf.obj (op W)) (ξ (v j)) * (Xk.presheaf.map (homOfLE hW).op).hom ((i.app U).hom (s j))) =
      ∑ j, algebraMap k (Xk'.presheaf.obj (op W')) (ξ (v j)) * (Xk'.presheaf.map (homOfLE hW').op).hom ((i'.app U').hom ((h.appLE U U' hU').hom (s j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hkcompat, hsq]
end FibreReadingPullback
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.SmallExtension Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.IsFibreReading.appLE_of_comp_eq
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) (i' : Xk' ⟶ X')
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U)
    (U' : X'.Opens) (hU' : U' ≤ h ⁻¹ᵁ U) (W' : Xk'.Opens) (hW' : W' ≤ i' ⁻¹ᵁ U') (hWk : W' ≤ hk ⁻¹ᵁ W)
    (δ : Γ(X, U)) (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').obj W')
    (hw' : ∀ ξ : Module.Dual k V, w' ξ = (hk.appLE W W' hWk).hom (w ξ))
    (hw : IsFibreReading V ι f fk i U W hW δ w) :
    IsFibreReading V ι f' fk' i' U' W' hW' ((h.appLE U U' hU').hom δ) w' := by p2m_exact_reverting @_root_.FermatProofs.FibreReadingPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_pullback_eq_unitPullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
p2m_open "AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

namespace PicDeformationCocyclePullback

variable {k : Type u} [Field k] {Xk Xk' : Scheme.{u}}
  {fk : Xk ⟶ Spec (CommRingCat.of k)} {fk' : Xk' ⟶ Spec (CommRingCat.of k)}

theorem unitPullback_add (hk : Xk' ⟶ Xk) (𝒲 : Xk'.OrderedAffineCover) (𝒦 : Xk.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ hk ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z z' : (OModulePresheaf.unit fk).cochain 𝒦 n) :
    OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n (z + z') =
      OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n z +
        OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n z' := by
  classical
  funext s
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · simp only [OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj, Pi.add_apply]
    change ((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) •
        (hk.appLE _ _ (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom ((show ↑Γ(Xk, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) from z _) + (show ↑Γ(Xk, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) from z' _)) =
      ((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) • (hk.appLE _ _ (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom (z _) +
      ((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) • (hk.appLE _ _ (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom (z' _)
    rw [map_add, smul_add]
  · simp only [OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj, Pi.add_apply, add_zero]

theorem unitPullback_smul (hk : Xk' ⟶ Xk) (hfk : hk ≫ fk = fk') (𝒲 : Xk'.OrderedAffineCover) (𝒦 : Xk.OrderedAffineCover)
    (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ hk ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (c : k)
    (z : (OModulePresheaf.unit fk).cochain 𝒦 n) :
    OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n (c • z) =
      c • OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n z := by
  classical
  funext s
  by_cases hinj : Function.Injective (lam ∘ s.1)
  · simp only [OModulePresheaf.unitPullback_apply_of_injective _ _ _ _ _ _ _ _ hinj, Pi.smul_apply]
    letI := algebraOfHom fk (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj))
    letI := algebraOfHom fk' (𝒲.inter s)
    have hcomp : (hk.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom
        (algebraMap k _ c) = algebraMap k _ c := by
      show (hk.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom
          ((fk.appLE ⊤ _ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) =
        (fk'.appLE ⊤ _ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
      have := congrArg (fun q => q.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
        (Scheme.Hom.appLE_comp_appLE hk fk ⊤ (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) le_top
          (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      rw [this]; subst hfk; rfl
    change ((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) •
        (hk.appLE _ _ (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom (algebraMap k _ c * (show ↑Γ(Xk, 𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) from z _)) =
      algebraMap k _ c * (((Equiv.Perm.sign (Tuple.sort (lam ∘ s.1)) : ℤˣ) : ℤ) •
        (hk.appLE _ _ (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom (z _))
    rw [map_mul, hcomp, mul_smul_comm]
  · simp only [OModulePresheaf.unitPullback_apply_of_not_injective _ _ _ _ _ _ _ _ hinj, Pi.smul_apply, smul_zero]

noncomputable def unitPullbackLin (hk : Xk' ⟶ Xk) (hfk : hk ≫ fk = fk') (𝒲 : Xk'.OrderedAffineCover)
    (𝒦 : Xk.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι) (hlam : ∀ w, 𝒲.U w ≤ hk ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) :
    (OModulePresheaf.unit fk).cochain 𝒦 n →ₗ[k] (OModulePresheaf.unit fk').cochain 𝒲 n where
  toFun := OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam n
  map_add' := unitPullback_add hk 𝒲 𝒦 lam hlam n
  map_smul' := unitPullback_smul hk hfk 𝒲 𝒦 lam hlam n

theorem sort_pair_eq_swap {ι : Type u} [LinearOrder ι] (f : Fin 2 → ι) (h : f 1 < f 0) : Tuple.sort f = Equiv.swap 0 1 := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y
    · exact le_rfl
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact h.le
    · exact absurd hxy (by decide)
    · exact le_rfl
  · intro x y hxy hfe
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hfe; exact absurd hfe h.ne
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)

theorem injective_pair {ι : Type u} (f : Fin 2 → ι) (h : f 0 ≠ f 1) : Function.Injective f := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

theorem monotone_pair {ι : Type u} [Preorder ι] (f : Fin 2 → ι) (h : f 0 ≤ f 1) : Monotone f := by
  intro x y hxy
  fin_cases x <;> fin_cases y
  · exact le_rfl
  · exact h
  · exact absurd hxy (by decide)
  · exact le_rfl

theorem unitPullback_one_of_lt (hk : Xk' ⟶ Xk) (𝒲 : Xk'.OrderedAffineCover) (𝒦 : Xk.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ hk ⁻¹ᵁ 𝒦.U (lam w)) (z : (OModulePresheaf.unit fk).cochain 𝒦 1) (s : 𝒲.Idx 1)
    (hinj : Function.Injective (lam ∘ s.1)) (hlt : lam (s.1 0) < lam (s.1 1)) :
    OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam 1 z s =
      (hk.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom
        (z (𝒲.sortIdx 𝒦 lam s hinj)) := by
  have hsort : Tuple.sort (lam ∘ s.1) = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr (monotone_pair _ hlt.le)
  rw [OModulePresheaf.unitPullback_apply_of_injective hk 𝒲 𝒦 lam hlam 1 z s hinj, hsort, Equiv.Perm.sign_refl, Units.val_one,
    one_smul]
  rfl

theorem unitPullback_one_of_gt (hk : Xk' ⟶ Xk) (𝒲 : Xk'.OrderedAffineCover) (𝒦 : Xk.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ hk ⁻¹ᵁ 𝒦.U (lam w)) (z : (OModulePresheaf.unit fk).cochain 𝒦 1) (s : 𝒲.Idx 1)
    (hinj : Function.Injective (lam ∘ s.1)) (hgt : lam (s.1 1) < lam (s.1 0)) :
    OModulePresheaf.unitPullback (πX := fk') hk 𝒲 𝒦 lam hlam 1 z s =
      -(hk.appLE (𝒦.inter (𝒲.sortIdx 𝒦 lam s hinj)) (𝒲.inter s) (𝒲.inter_le_preimage_inter_sortIdx hk 𝒦 lam hlam s hinj)).hom
        (z (𝒲.sortIdx 𝒦 lam s hinj)) := by
  have hsort : Tuple.sort (lam ∘ s.1) = Equiv.swap 0 1 := sort_pair_eq_swap _ hgt
  rw [OModulePresheaf.unitPullback_apply_of_injective hk 𝒲 𝒦 lam hlam 1 z s hinj, hsort,
    Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_smul, one_smul]
  rfl

theorem mul_self_eq_zero_of_isFibreReading {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁) (hJ : ∀ v w : V, ι v * ι w = 0)
    {X Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X)
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ : Γ(X, U))
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W) (hw : IsFibreReading V ι f fk i U W hW δ w) :
    δ * δ = 0 := by
  letI := algebraOfHom f U
  obtain ⟨n, v, s, hδ, -⟩ := hw
  rw [← hδ, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, hJ, map_zero, zero_mul]

end PicDeformationCocyclePullback

open PicDeformationCocyclePullback in
theorem solution
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    (hJ : ∀ v w : V, ι v * ι w = 0)
    {X X' X₀ X₀' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) [IsAffineHom i] (i' : Xk' ⟶ X') [IsAffineHom i']
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (hlamk : ∀ w, (𝒲.comap i').U w ≤ hk ⁻¹ᵁ (𝒰.comap i).U (lam w))
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    ∃ w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').cochain (𝒲.comap i') 1,
      (∀ ξ : Module.Dual k V,
        w' ξ = OModulePresheaf.unitPullback (πX := fk') hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ)) ∧
      IsPicDeformationCocycle V ι f' fk' i' g' 𝒲 ((Scheme.Modules.pullback h).obj M)
        (((Scheme.Modules.pullbackComp g' h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀)
        w' := by
  classical
  obtain ⟨τ, e, e', hee', hdisc, hread⟩ := hw
  obtain ⟨τ', hτ'chart, hT0, hTplus, hTminus⟩ := AlgebraicGeometry.Scheme.Modules.CechTrivialisation.exists_refinement_transition_eq h 𝒰 𝒲 lam hlam M τ

  let w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').cochain (𝒲.comap i') 1 :=
    (unitPullbackLin hk hfk (𝒲.comap i') (𝒰.comap i) lam hlamk 1).comp w
  have hw'eq : ∀ ξ, w' ξ = OModulePresheaf.unitPullback (πX := fk') hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ) :=
    fun ξ => rfl
  refine ⟨w', hw'eq, ?_⟩

  let E : ∀ a : 𝒲.ι, Γ(X', 𝒲.U a) := fun a => (h.appLE (𝒰.U (lam a)) (𝒲.U a) (hlam a)).hom (e (lam a))
  let E' : ∀ a : 𝒲.ι, Γ(X', 𝒲.U a) := fun a => (h.appLE (𝒰.U (lam a)) (𝒲.U a) (hlam a)).hom (e' (lam a))
  refine ⟨τ', E, E', fun a => by simp only [E, E', ← map_mul, hee', map_one], ?_, ?_⟩
  ·
    intro a
    rw [AlgebraicGeometry.Scheme.Modules.unitAutSection_comap_refinement_eq_appLE g g' h h₀ hh₀ 𝒰 𝒲 lam hlam M τ τ' a (hτ'chart a) φ₀, ← hdisc (lam a)]
    show ((h.appLE (𝒰.U (lam a)) (𝒲.U a) (hlam a)) ≫ g'.app (𝒲.U a)).hom (e (lam a)) =
      (g.app (𝒰.U (lam a)) ≫ h₀.appLE _ _ _).hom (e (lam a))
    rw [Scheme.Hom.app_eq_appLE g', Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE g, Scheme.Hom.appLE_comp_appLE]
    have key : ∀ (p q : X₀' ⟶ X) (hpq : p = q) (e₁ : g' ⁻¹ᵁ 𝒲.U a ≤ p ⁻¹ᵁ 𝒰.U (lam a))
        (e₂ : g' ⁻¹ᵁ 𝒲.U a ≤ q ⁻¹ᵁ 𝒰.U (lam a)),
        (p.appLE (𝒰.U (lam a)) _ e₁).hom (e (lam a)) = (q.appLE (𝒰.U (lam a)) _ e₂).hom (e (lam a)) := by
      intro p q hpq e₁ e₂; subst hpq; rfl
    exact key _ _ hh₀.symm _ _
  ·
    intro s

    have resE : ∀ (c : 𝒰.ι) (x : Γ(X, 𝒰.U c)) (j : Fin 2) (p : 𝒲.U (s.1 j) ≤ h ⁻¹ᵁ 𝒰.U c),
        (X'.presheaf.map (homOfLE (𝒲.inter_le s j)).op).hom ((h.appLE (𝒰.U c) (𝒲.U (s.1 j)) p).hom x) =
          (h.appLE (𝒰.U c) (𝒲.inter s) ((𝒲.inter_le s j).trans p)).hom x := by
      intro c x j p
      exact congrArg (fun q => q.hom x) (Scheme.Hom.appLE_map h p (homOfLE (𝒲.inter_le s j)).op)

    have keyE : ∀ (c d : 𝒰.ι) (hcd : c = d) (x : ∀ a, Γ(X, 𝒰.U a)) (p : 𝒲.inter s ≤ h ⁻¹ᵁ 𝒰.U c) (q : 𝒲.inter s ≤ h ⁻¹ᵁ 𝒰.U d),
        (h.appLE (𝒰.U c) (𝒲.inter s) p).hom (x c) = (h.appLE (𝒰.U d) (𝒲.inter s) q).hom (x d) := by
      intro c d hcd x p q; subst hcd; rfl
    have overlap_one_tmul_smul : s.1 0 < s.1 1 := s.2 (by decide)
    rw [resE (lam (s.1 0)) (e' (lam (s.1 0))) 0 (hlam _), resE (lam (s.1 1)) (e (lam (s.1 1))) 1 (hlam _)]
    rcases lt_trichotomy (lam (s.1 0)) (lam (s.1 1)) with hlt | heq | hgt
    ·
      have hinj : Function.Injective (lam ∘ s.1) := injective_pair _ hlt.ne
      have hsort : Tuple.sort (lam ∘ s.1) = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr (monotone_pair _ hlt.le)
      set σ := 𝒲.sortIdx 𝒰 lam s hinj with hσ
      have hσ0 : σ.1 0 = lam (s.1 0) := by
        show ((lam ∘ s.1) ∘ ⇑(Tuple.sort (lam ∘ s.1))) 0 = _; rw [hsort]; rfl
      have hσ1 : σ.1 1 = lam (s.1 1) := by
        show ((lam ∘ s.1) ∘ ⇑(Tuple.sort (lam ∘ s.1))) 1 = _; rw [hsort]; rfl
      have P : 𝒲.inter s ≤ h ⁻¹ᵁ 𝒰.inter σ := 𝒲.inter_le_preimage_inter_sortIdx h 𝒰 lam hlam s hinj
      have hread' := AlgebraicGeometry.SmallExtension.IsFibreReading.appLE_of_comp_eq V ι f f' fk fk' i i' h hh hk hhk hfk
        (𝒰.inter σ) ((𝒰.comap i).inter σ) (𝒰.comap_inter_le i σ) (𝒲.inter s) P ((𝒲.comap i').inter s)
        (𝒲.comap_inter_le i' s) ((𝒲.comap i').inter_le_preimage_inter_sortIdx hk (𝒰.comap i) lam hlamk s hinj)
        _ ((LinearMap.proj σ).comp w) ((LinearMap.proj s).comp w')
        (fun ξ => unitPullback_one_of_lt hk (𝒲.comap i') (𝒰.comap i) lam hlamk (w ξ) s hinj hlt) (hread σ)
      convert hread' using 2
      rw [hTplus s hinj hlt, map_sub, map_one, map_mul, map_mul]
      change _ = (h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom (τ.transition σ) *
        (h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom ((X.presheaf.map (homOfLE (𝒰.inter_le σ 0)).op).hom (e' (σ.1 0))) *
        (h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom ((X.presheaf.map (homOfLE (𝒰.inter_le σ 1)).op).hom (e (σ.1 1))) - 1
      have r0 := congrArg (fun q => q.hom (e' (σ.1 0))) (Scheme.Hom.map_appLE h P (homOfLE (𝒰.inter_le σ 0)).op)
      have r1 := congrArg (fun q => q.hom (e (σ.1 1))) (Scheme.Hom.map_appLE h P (homOfLE (𝒰.inter_le σ 1)).op)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at r0 r1
      rw [r0, r1, keyE _ _ hσ0 e' _ ((𝒲.inter_le s 0).trans (hlam _)), keyE _ _ hσ1 e _ ((𝒲.inter_le s 1).trans (hlam _))]
      rfl
    ·
      have hninj : ¬ Function.Injective (lam ∘ s.1) := fun hinj => absurd (hinj heq) (by decide)
      have hzero : (LinearMap.proj s).comp w' = 0 := by
        ext ξ
        show OModulePresheaf.unitPullback (πX := fk') hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ) s = 0
        exact OModulePresheaf.unitPullback_apply_of_not_injective hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ) s hninj
      rw [hzero, hT0 s heq, one_mul]
      have hone : (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) *
          (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) = 1 := by
        rw [keyE _ _ heq.symm e ((𝒲.inter_le s 1).trans (hlam _)) ((𝒲.inter_le s 0).trans (hlam _)), ← map_mul,
          mul_comm, hee', map_one]
      rw [hone, sub_self]
      exact (AlgebraicGeometry.SmallExtension.isFibreReading_operations_and_exists V ι f' fk' i' (𝒲.inter s) ((𝒲.comap i').inter s) (𝒲.comap_inter_le i' s)).1
    ·
      have hinj : Function.Injective (lam ∘ s.1) := injective_pair _ hgt.ne'
      have hsort : Tuple.sort (lam ∘ s.1) = Equiv.swap 0 1 := sort_pair_eq_swap _ hgt
      set σ := 𝒲.sortIdx 𝒰 lam s hinj with hσ
      have hσ0 : σ.1 0 = lam (s.1 1) := by
        show ((lam ∘ s.1) ∘ ⇑(Tuple.sort (lam ∘ s.1))) 0 = _; rw [hsort]; rfl
      have hσ1 : σ.1 1 = lam (s.1 0) := by
        show ((lam ∘ s.1) ∘ ⇑(Tuple.sort (lam ∘ s.1))) 1 = _; rw [hsort]; rfl
      have P : 𝒲.inter s ≤ h ⁻¹ᵁ 𝒰.inter σ := 𝒲.inter_le_preimage_inter_sortIdx h 𝒰 lam hlam s hinj

      have hread' := AlgebraicGeometry.SmallExtension.IsFibreReading.appLE_of_comp_eq V ι f f' fk fk' i i' h hh hk hhk hfk
        (𝒰.inter σ) ((𝒰.comap i).inter σ) (𝒰.comap_inter_le i σ) (𝒲.inter s) P ((𝒲.comap i').inter s)
        (𝒲.comap_inter_le i' s) ((𝒲.comap i').inter_le_preimage_inter_sortIdx hk (𝒰.comap i) lam hlamk s hinj)
        _ ((LinearMap.proj σ).comp w) (-((LinearMap.proj s).comp w'))
        (fun ξ => by
          show -(OModulePresheaf.unitPullback (πX := fk') hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ) s) = _
          rw [unitPullback_one_of_gt hk (𝒲.comap i') (𝒰.comap i) lam hlamk (w ξ) s hinj hgt]
          exact neg_neg _) (hread σ)
      have hneg := ((AlgebraicGeometry.SmallExtension.isFibreReading_operations_and_exists V ι f' fk' i' (𝒲.inter s) ((𝒲.comap i').inter s)
        (𝒲.comap_inter_le i' s)).2.2.2.1 _ _ hread')
      rw [neg_neg] at hneg

      have hD2 := mul_self_eq_zero_of_isFibreReading V ι hJ f' fk' i' _ _ _ _ _ hread'
      set D : Γ(X', 𝒲.inter s) := ((h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom
        (τ.transition σ * (X.presheaf.map (homOfLE (𝒰.inter_le σ 0)).op).hom (e' (σ.1 0)) *
          (X.presheaf.map (homOfLE (𝒰.inter_le σ 1)).op).hom (e (σ.1 1)) - 1)) with hD
      have r0 := congrArg (fun q => q.hom (e' (σ.1 0))) (Scheme.Hom.map_appLE h P (homOfLE (𝒰.inter_le σ 0)).op)
      have r1 := congrArg (fun q => q.hom (e (σ.1 1))) (Scheme.Hom.map_appLE h P (homOfLE (𝒰.inter_le σ 1)).op)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at r0 r1
      have hD' : 1 + D = (h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom (τ.transition σ) *
          (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e' (lam (s.1 1))) *
          (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e (lam (s.1 0))) := by
        rw [hD, map_sub, map_one, map_mul, map_mul, r0, r1,
          keyE _ _ hσ0 e' _ ((𝒲.inter_le s 1).trans (hlam _)), keyE _ _ hσ1 e _ ((𝒲.inter_le s 0).trans (hlam _))]
        abel
      have hprod : (1 + (τ'.transition s *
            (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) *
            (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) - 1)) *
          (1 + D) = 1 := by
        rw [hD']
        have hT := hTminus s hinj hgt
        have h0 : (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) *
            (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e (lam (s.1 0))) = 1 := by
          rw [← map_mul, mul_comm, hee', map_one]
        have h1 : (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) *
            (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e' (lam (s.1 1))) = 1 := by
          rw [← map_mul, hee', map_one]
        have hT' : τ'.transition s * (h.appLE (𝒰.inter σ) (𝒲.inter s) P).hom (τ.transition σ) = 1 := hT
        linear_combination ((h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) * (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) * (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e' (lam (s.1 1))) * (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e (lam (s.1 0)))) * hT' +
          ((h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) * (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e (lam (s.1 0)))) * h1 + h0
      have hinv : (1 + D) * (1 - D) = 1 := by linear_combination (-1 : _) * hD2
      have hδ' : τ'.transition s *
            (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) *
            (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) - 1 = -D := by
        linear_combination (1 - D) * hprod + (1 + (τ'.transition s *
            (h.appLE (𝒰.U (lam (s.1 0))) (𝒲.inter s) ((𝒲.inter_le s 0).trans (hlam _))).hom (e' (lam (s.1 0))) *
            (h.appLE (𝒰.U (lam (s.1 1))) (𝒲.inter s) ((𝒲.inter_le s 1).trans (hlam _))).hom (e (lam (s.1 1))) - 1)) * hD2
      rw [hδ']
      exact hneg
end S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_pullback_eq_unitPullback
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.exists_isPicDeformationCocycle_pullback_eq_unitPullback
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    (hJ : ∀ v w : V, ι v * ι w = 0)
    {X X' X₀ X₀' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (g : X₀ ⟶ X) [IsAffineHom g] (g' : X₀' ⟶ X') [IsAffineHom g']
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) [IsAffineHom i] (i' : Xk' ⟶ X') [IsAffineHom i']
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (h₀ : X₀' ⟶ X₀) (hh₀ : h₀ ≫ g = g' ≫ h)
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (𝒰 : X.OrderedAffineCover) (𝒲 : X'.OrderedAffineCover) (lam : 𝒲.ι → 𝒰.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒰.U (lam w))
    (hlamk : ∀ w, (𝒲.comap i').U w ≤ hk ⁻¹ᵁ (𝒰.comap i).U (lam w))
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    ∃ w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').cochain (𝒲.comap i') 1,
      (∀ ξ : Module.Dual k V,
        w' ξ = OModulePresheaf.unitPullback (πX := fk') hk (𝒲.comap i') (𝒰.comap i) lam hlamk 1 (w ξ)) ∧
      IsPicDeformationCocycle V ι f' fk' i' g' 𝒲 ((Scheme.Modules.pullback h).obj M)
        (((Scheme.Modules.pullbackComp g' h).app M) ≪≫
          ((Scheme.Modules.pullbackCongr hh₀.symm).app M) ≪≫
          ((Scheme.Modules.pullbackComp h₀ g).app M).symm ≪≫
          (Scheme.Modules.pullback h₀).mapIso φ₀ ≪≫
          Scheme.Modules.pullbackUnitIso h₀)
        w' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_pullback_eq_unitPullback.solution
end
