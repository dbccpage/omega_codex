import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CochainPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Deformations.CechPicardObstruction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.UnitIsoConjugateGlobalOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TransitionCocycle
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NilpotentThickenings.PullbackSectionsKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.FibreReadingUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.FibreReadingOperations
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TransitionPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.AffinePreimagePushout
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.UnitAutomorphismSectionMultiplicative
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.TrivialOfUnitTransitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.PicardDeformationCocyclePullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.PicardDeformationCocycleCohomologous
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechTrivialisation.Existence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianInversionOnFirstCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.PullbackOfCommSquare
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.Equivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.CechCohomology.JacobianCoboundaryOfSectionPullbacks
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CommonRefinement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.PicardDeformationCocycleUnitChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GlobalSections.LiftingUnits
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmallExtension.PicardDeformationCocycleTrivial
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry Opposite TopologicalSpace"

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme IsAffineOpen.iInf Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Hom.appTop Scheme.Opens.topIso_hom Scheme.Hom.naturality Flat Scheme.homOfLE_homOfLE IsSeparated Scheme.homOfLE_app IsAffineOpen Scheme.Modules Scheme.Opens Scheme.Hom.appLE_map IsAffineHom Scheme.ΓSpecIso OModulePresheaf OModulePresheaf.d_apply OModulePresheaf.unit Scheme.TwoAffineOpenCover Scheme.Modules.CechTrivialisation SmallExtension.IsFibreReading Scheme.Modules.homEquiv_symm_app_pullbackLocalSection Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Scheme.Modules.CechTrivialisation.isUnit_transition_and_transition_face_mul_eq IsPullback.surjective_app_and_ker_app_eq_map_ker_of_isAffineOpen SmallExtension.IsFibreReading.eq_of_isFibreReading_of_flat SmallExtension.isFibreReading_operations_and_exists Scheme.Modules.CechTrivialisation.comap_transition"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Hom.id_app Hom Γ Modules.Hom.comp_app Hom.app topIso_hom Modules.Hom topIso Modules.Hom.id_app Modules.Hom.app Hom.appTop Opens.topIso_hom Hom.naturality homOfLE_homOfLE Hom.comp_app homOfLE_app Modules Opens residue homOfLE_ι Hom.appLE_map restrict PresheafOfModules ΓSpecIso OrderedAffineCover TwoAffineOpenCover Modules.CechTrivialisation Modules.homEquiv_symm_app_pullbackLocalSection Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom Modules.CechTrivialisation.isUnit_transition_and_transition_face_mul_eq Modules.CechTrivialisation.comap_transition"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pullback presheaf Hom.comp_app Hom pseudofunctor_associativity Hom.id_app Hom.app pullbackCongr pullbackPushforwardAdjunction restrict map_smul pullbackComp pullbackUnitIso unitAutSection CechTrivialisation CechTrivialisation.restrict pullbackLocalSection pullbackLocalSection_app homEquiv_symm_app_pullbackLocalSection pullbackComp_hom_app_comp_pullbackUnitIso_hom CechTrivialisation.isUnit_transition_and_transition_face_mul_eq CechTrivialisation.comap_transition"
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

p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules"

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
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules"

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
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules"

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
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules"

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
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.UnitAutSectionTransition"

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

namespace PicDeformationCocycleExistence
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

lemma presheaf_map_op_apply_eq {Y : Scheme.{u}} {U V : Y.Opens} (f g : U ⟶ V) (x : Y.presheaf.obj (op V)) :
    (Y.presheaf.map f.op).hom x = (Y.presheaf.map g.op).hom x := by
  rw [Subsingleton.elim f g]

lemma presheaf_map_map {Y : Scheme.{u}} {U V W : Y.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (x : Y.presheaf.obj (op U)) :
    (Y.presheaf.map (homOfLE h₁).op).hom ((Y.presheaf.map (homOfLE h₂).op).hom x) =
      (Y.presheaf.map (homOfLE (h₁.trans h₂)).op).hom x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
  exact presheaf_map_op_apply_eq _ _ _

lemma presheaf_map_map' {Y : Scheme.{u}} {U V W : Y.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (h₃ : W ≤ U)
    (x : Y.presheaf.obj (op U)) :
    (Y.presheaf.map (homOfLE h₁).op).hom ((Y.presheaf.map (homOfLE h₂).op).hom x) =
      (Y.presheaf.map (homOfLE h₃).op).hom x :=
  presheaf_map_map h₁ h₂ x

lemma presheaf_map_map_self {Y : Scheme.{u}} {U V : Y.Opens} (h₁ : U ≤ V) (h₂ : V ≤ U) (x : Y.presheaf.obj (op U)) :
    (Y.presheaf.map (homOfLE h₁).op).hom ((Y.presheaf.map (homOfLE h₂).op).hom x) = x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (homOfLE h₁ ≫ homOfLE h₂) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id]
  rfl

lemma app_res {X Y : Scheme.{u}} (g : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (x : Y.presheaf.obj (op U)) :
    (g.app V).hom ((Y.presheaf.map (homOfLE h).op).hom x) =
      (X.presheaf.map (homOfLE (g.preimage_mono h : g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)).op).hom ((g.app U).hom x) := by
  have e := congrArg (fun φ => φ.hom x) (Scheme.Hom.naturality g (U := V) (U' := U) (homOfLE h).op)
  simp only [CategoryTheory.comp_apply] at e
  exact e.trans (presheaf_map_op_apply_eq _ _ _)

lemma res_congr {X : Scheme.{u}} {I : Type*} (O : I → X.Opens) (u : ∀ s, X.presheaf.obj (op (O s))) {s s' : I}
    (e : s = s') {W : X.Opens} (h : W ≤ O s) (h' : W ≤ O s') :
    (X.presheaf.map (homOfLE h).op).hom (u s) = (X.presheaf.map (homOfLE h').op).hom (u s') := by
  subst e; rfl

lemma res_algebraMap {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {U U' : X.Opens} (h : U' ≤ U) (b : R) :
    letI := algebraOfHom f U
    letI := algebraOfHom f U'
    (X.presheaf.map (homOfLE h).op).hom (algebraMap R Γ(X, U) b) = algebraMap R Γ(X, U') b := by
  show ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U le_top ≫ X.presheaf.map (homOfLE h).op).hom b =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ U' le_top).hom b
  rw [Scheme.Hom.appLE_map]

end PicDeformationCocycleExistence

namespace PicDeformationCocycleExistence
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.UnitAutSectionTransition"

section disc
variable {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {N : Y.Modules} (σ : CechTrivialisation 𝒱 N)
  (ψ : N ≅ SheafOfModules.unit Y.ringCatSheaf)

noncomputable def ΨW (W : Y.Opens) :
    (Scheme.Modules.pullback W.ι).obj N ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf :=
  (Scheme.Modules.pullback W.ι).mapIso ψ ≪≫ pullbackUnitIso W.ι

noncomputable def disc (a : 𝒱.ι) : Γ(Y, 𝒱.U a) := unitIsoSection (𝒱.U a) ((σ a).symm ≪≫ ΨW ψ (𝒱.U a))

theorem isUnit_disc (a : 𝒱.ι) : IsUnit (disc σ ψ a) := isUnit_unitIsoSection _ _

theorem disc_res_iso {a : 𝒱.ι} {W : Y.Opens} (hW : W ≤ 𝒱.U a) :
    (pullbackUnitIso (Y.homOfLE hW)).symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE hW)).mapIso ((σ a).symm ≪≫ ΨW ψ (𝒱.U a)) ≪≫
          pullbackUnitIso (Y.homOfLE hW) =
      (σ.restrict hW).symm ≪≫ ΨW ψ W := by
  have nat := (pullbackComp (Y.homOfLE hW) (𝒱.U a).ι).hom.naturality ψ.hom
  simp only [Functor.comp_map] at nat
  have u57 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackUnitIso_hom (Y.homOfLE hW) (𝒱.U a).ι
  have cn := congr_nat (Y.homOfLE_ι hW) ψ.hom
  have cu := congr_unit (Y.homOfLE_ι hW)
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, ΨW, CechTrivialisation.restrict, Iso.app_hom, Category.assoc]
  erw [← u57]
  erw [reassoc_of% nat]
  congr 3
  rw [← cu, ← Category.assoc, ← cn, Category.assoc]

theorem disc_res {a : 𝒱.ι} {W : Y.Opens} (hW : W ≤ 𝒱.U a) :
    (Y.presheaf.map (homOfLE hW).op).hom (disc σ ψ a) = unitIsoSection W ((σ.restrict hW).symm ≪≫ ΨW ψ W) := by
  rw [disc, ← unitAutSection_conj hW, disc_res_iso]

theorem transition_mul_disc_res (s : 𝒱.Idx 1) :
    σ.transition s * (Y.presheaf.map (homOfLE (𝒱.inter_le s 1)).op).hom (disc σ ψ (s.1 1)) =
      (Y.presheaf.map (homOfLE (𝒱.inter_le s 0)).op).hom (disc σ ψ (s.1 0)) := by
  rw [disc_res, disc_res, transition_eq_θ, θ, ← unitIsoSection_trans, symm_trans_trans_symm_trans]

end disc

lemma tri {R : Type*} [CommRing R] (Uab Ubc Uac Ea' Eb Eb' Ec : R)
    (hcoc : Uab * Ubc = Uac) (hb : Eb * Eb' = 1)
    (h02 : (Uab * Ea' * Eb - 1) * (Ubc * Eb' * Ec - 1) = 0) :
    (Ubc * Eb' * Ec - 1) - (Uac * Ea' * Ec - 1) + (Uab * Ea' * Eb - 1) = 0 := by
  linear_combination (-1 : R) * h02 + (Uab * Ubc * Ea' * Ec) * hb + (Ea' * Ec) * hcoc

lemma exists_lift_unit {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
    (hker : ∀ x y : A, φ x = 0 → φ y = 0 → x * y = 0) (t : B) (ht : IsUnit t) :
    ∃ ab : A × A, φ ab.1 = t ∧ ab.1 * ab.2 = 1 := by
  obtain ⟨a, ha⟩ := hφ t
  obtain ⟨b, hb⟩ := hφ (↑ht.unit⁻¹ : B)
  have he : φ (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ha, hb, IsUnit.mul_val_inv, sub_self]
  refine ⟨⟨a, b * (2 - a * b)⟩, ha, ?_⟩
  have h2 := hker _ _ he he
  linear_combination (-1 : A) * h2

end PicDeformationCocycleExistence

namespace PicDeformationCocycleExistence
p2m_open "AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.AlgebraicGeometry.Scheme.Modules FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.UnitAutSectionTransition IsLocalRing AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

theorem main
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf) :
    ∃ w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1,
      IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w ∧
      ∀ ξ : Module.Dual (ResidueField B₁) V, (OModulePresheaf.unit fk).d (𝒰.comap i) 1 (w ξ) = 0 := by
  classical
  obtain ⟨-, hcoc⟩ :=
    AlgebraicGeometry.Scheme.Modules.CechTrivialisation.isUnit_transition_and_transition_face_mul_eq 𝒰 M τ

  haveI hdiag : IsAffineHom (pullback.diagonal (terminal.from X)) := by
    have e : terminal.from X = f ≫ terminal.from _ := terminal.hom_ext _ _
    rw [e]; infer_instance
  have isAffineOpen_coverInter : ∀ {n : ℕ} (s : 𝒰.Idx n), IsAffineOpen (𝒰.inter s) := fun s =>
    IsAffineOpen.iInf fun j => 𝒰.isAffineOpen _

  have hJJ0 : RingHom.ker π * RingHom.ker π = ⊥ :=
    le_bot_iff.mp ((Ideal.mul_mono_right hI).trans hsmall.le)
  have hnil : IsNilpotent (RingHom.ker π) := ⟨2, by rw [pow_two]; exact hJJ0⟩

  have H2 := fun (U : X.Opens) (hU : IsAffineOpen U) =>
    AlgebraicGeometry.IsPullback.surjective_app_and_ker_app_eq_map_ker_of_isAffineOpen π hπ hnil f f₀ g hg U hU
  have hker0 : ∀ (U : X.Opens), IsAffineOpen U → ∀ x y : Γ(X, U),
      (g.app U).hom x = 0 → (g.app U).hom y = 0 → x * y = 0 := by
    intro U hU x y hx hy
    letI := algebraOfHom f U
    have hx' : x ∈ (RingHom.ker π).map (algebraMap B₁ Γ(X, U)) := by rw [← (H2 U hU).2]; exact hx
    have hy' : y ∈ (RingHom.ker π).map (algebraMap B₁ Γ(X, U)) := by rw [← (H2 U hU).2]; exact hy
    have hxy := Ideal.mul_mem_mul hx' hy'
    rwa [← Ideal.map_mul, hJJ0, Ideal.map_bot, Ideal.mem_bot] at hxy

  let d : ∀ a : 𝒰.ι, Γ(X₀, g ⁻¹ᵁ 𝒰.U a) := fun a => disc (τ.comap g) φ₀ a
  have hl : ∀ a : 𝒰.ι, ∃ ab : Γ(X, 𝒰.U a) × Γ(X, 𝒰.U a),
      (g.app (𝒰.U a)).hom ab.1 = d a ∧ ab.1 * ab.2 = 1 := fun a =>
    exists_lift_unit (g.app (𝒰.U a)).hom (H2 _ (𝒰.isAffineOpen a)).1 (hker0 _ (𝒰.isAffineOpen a)) (d a)
      (isUnit_disc (τ.comap g) φ₀ a)
  choose ee hee using hl
  have hd' : ∀ a : 𝒰.ι, d a * (g.app (𝒰.U a)).hom (ee a).2 = 1 := fun a => by
    rw [← (hee a).1, ← map_mul, (hee a).2, map_one]

  let δ : ∀ s : 𝒰.Idx 1, Γ(X, 𝒰.inter s) := fun s =>
    τ.transition s * (X.presheaf.map (homOfLE (𝒰.inter_le s 0)).op).hom (ee (s.1 0)).2 *
      (X.presheaf.map (homOfLE (𝒰.inter_le s 1)).op).hom (ee (s.1 1)).1 - 1
  have hgδ : ∀ s : 𝒰.Idx 1, (g.app (𝒰.inter s)).hom (δ s) = 0 := by
    intro s
    have KEY := transition_mul_disc_res (τ.comap g) φ₀ s
    have H8 := AlgebraicGeometry.Scheme.Modules.CechTrivialisation.comap_transition g 𝒰 M τ s

    have hρ : (X₀.presheaf.map (homOfLE (𝒰.comap_inter_le g s)).op).hom
        ((g.app (𝒰.inter s)).hom (τ.transition s) *
          (X₀.presheaf.map (homOfLE (g.preimage_mono (𝒰.inter_le s 0) : g ⁻¹ᵁ 𝒰.inter s ≤ g ⁻¹ᵁ 𝒰.U (s.1 0))).op).hom
            ((g.app (𝒰.U (s.1 0))).hom (ee (s.1 0)).2) *
          (X₀.presheaf.map (homOfLE (g.preimage_mono (𝒰.inter_le s 1) : g ⁻¹ᵁ 𝒰.inter s ≤ g ⁻¹ᵁ 𝒰.U (s.1 1))).op).hom
            (d (s.1 1))) = 1 := by
      rw [map_mul, map_mul, ← H8]
      erw [presheaf_map_map, presheaf_map_map]
      rw [mul_right_comm]
      erw [KEY]
      erw [← map_mul, hd', map_one]
    have hone : (g.app (𝒰.inter s)).hom
        (τ.transition s * (X.presheaf.map (homOfLE (𝒰.inter_le s 0)).op).hom (ee (s.1 0)).2 *
          (X.presheaf.map (homOfLE (𝒰.inter_le s 1)).op).hom (ee (s.1 1)).1) = 1 := by
      rw [map_mul, map_mul, app_res g (𝒰.inter_le s 0), app_res g (𝒰.inter_le s 1), (hee (s.1 1)).1]
      have e1 := congrArg (X₀.presheaf.map (homOfLE (𝒰.le_comap_inter g s)).op).hom hρ
      rwa [presheaf_map_map_self, map_one] at e1
    simp only [δ, map_sub, map_one]
    rw [hone, sub_self]

  have hfam : ∀ s : 𝒰.Idx 1, ∃ (n : ℕ) (v : Fin n → V) (sec : Fin n → Γ(X, 𝒰.inter s)),
      (letI := algebraOfHom f (𝒰.inter s)
       (∑ j, algebraMap B₁ (X.presheaf.obj (op (𝒰.inter s))) (ι (v j)) * sec j) = δ s) := by
    intro s
    letI := algebraOfHom f (𝒰.inter s)
    have hmem : δ s ∈ (RingHom.ker π).map (algebraMap B₁ Γ(X, 𝒰.inter s)) := by
      rw [← (H2 _ (isAffineOpen_coverInter s)).2]; exact hgδ s
    rw [Ideal.map, Submodule.mem_span_set'] at hmem
    obtain ⟨n, cf, gen, hsum⟩ := hmem
    have hgen : ∀ l : Fin n, ∃ v : V, algebraMap B₁ Γ(X, 𝒰.inter s) (ι v) = (gen l : Γ(X, 𝒰.inter s)) := by
      intro l
      obtain ⟨b, hb, hbe⟩ := (gen l).2
      have hb' : b ∈ LinearMap.range ι := by
        rw [hιI, Submodule.restrictScalars_mem]; exact hb
      obtain ⟨v, rfl⟩ := hb'
      exact ⟨v, hbe⟩
    choose v hv using hgen
    refine ⟨n, v, cf, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hv, smul_eq_mul, mul_comm]
  choose nn vv ss hsum using hfam

  let m : ∀ s : 𝒰.Idx 1, Fin (nn s) → (OModulePresheaf.unit fk).obj ((𝒰.comap i).inter s) := fun s j =>
    (OModulePresheaf.unit fk).res (𝒰.comap_inter_le i s)
      (show (OModulePresheaf.unit fk).obj (i ⁻¹ᵁ 𝒰.inter s) from (i.app (𝒰.inter s)).hom (ss s j))
  let w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1 :=
    { toFun := fun ξ s => ∑ j, ξ (vv s j) • m s j
      map_add' := fun ξ ξ' => by
        funext s
        simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun a ξ => by
        funext s
        simp only [LinearMap.smul_apply, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  have hread : ∀ s : 𝒰.Idx 1,
      IsFibreReading V ι f fk i (𝒰.inter s) ((𝒰.comap i).inter s) (𝒰.comap_inter_le i s) (δ s)
        ((LinearMap.proj s).comp w) := fun s =>
    ⟨nn s, vv s, ss s, hsum s, fun ξ => rfl⟩
  refine ⟨w, ⟨τ, fun a => (ee a).1, fun a => (ee a).2, fun a => (hee a).2, fun a => (hee a).1, fun s => hread s⟩, ?_⟩

  intro ξ
  funext t

  have hz : ∀ j : Fin 3, (g.app (𝒰.inter t)).hom
      ((X.presheaf.map (homOfLE (𝒰.inter_le_inter_face t j)).op).hom (δ (𝒰.face t j))) = 0 := by
    intro j; rw [app_res, hgδ, map_zero]
  have h02 := hker0 _ (isAffineOpen_coverInter t) _ _ (hz 2) (hz 0)

  have c20 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 2).trans (𝒰.inter_le (𝒰.face t 2) 0))).op).hom
        (ee ((𝒰.face t 2).1 0)).2 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 0)).op).hom (ee (t.1 0)).2 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).2) rfl _ _
  have c21 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 2).trans (𝒰.inter_le (𝒰.face t 2) 1))).op).hom
        (ee ((𝒰.face t 2).1 1)).1 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 1)).op).hom (ee (t.1 1)).1 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).1) rfl _ _
  have c00 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 0).trans (𝒰.inter_le (𝒰.face t 0) 0))).op).hom
        (ee ((𝒰.face t 0).1 0)).2 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 1)).op).hom (ee (t.1 1)).2 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).2) rfl _ _
  have c01 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 0).trans (𝒰.inter_le (𝒰.face t 0) 1))).op).hom
        (ee ((𝒰.face t 0).1 1)).1 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 2)).op).hom (ee (t.1 2)).1 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).1) rfl _ _
  have c10 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 1).trans (𝒰.inter_le (𝒰.face t 1) 0))).op).hom
        (ee ((𝒰.face t 1).1 0)).2 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 0)).op).hom (ee (t.1 0)).2 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).2) rfl _ _
  have c11 : (X.presheaf.map (homOfLE ((𝒰.inter_le_inter_face t 1).trans (𝒰.inter_le (𝒰.face t 1) 1))).op).hom
        (ee ((𝒰.face t 1).1 1)).1 =
      (X.presheaf.map (homOfLE (𝒰.inter_le t 2)).op).hom (ee (t.1 2)).1 :=
    res_congr (fun a => 𝒰.U a) (fun a => (ee a).1) rfl _ _
  have hb : (X.presheaf.map (homOfLE (𝒰.inter_le t 1)).op).hom (ee (t.1 1)).1 *
      (X.presheaf.map (homOfLE (𝒰.inter_le t 1)).op).hom (ee (t.1 1)).2 = 1 := by
    rw [← map_mul, (hee _).2, map_one]
  have hΔ : (X.presheaf.map (homOfLE (𝒰.inter_le_inter_face t 0)).op).hom (δ (𝒰.face t 0)) -
      (X.presheaf.map (homOfLE (𝒰.inter_le_inter_face t 1)).op).hom (δ (𝒰.face t 1)) +
      (X.presheaf.map (homOfLE (𝒰.inter_le_inter_face t 2)).op).hom (δ (𝒰.face t 2)) = 0 := by
    simp only [δ, map_sub, map_mul, map_one, presheaf_map_map] at h02 ⊢
    rw [c20, c21, c00, c01] at h02
    rw [c20, c21, c00, c01, c10, c11]
    linear_combination (tri _ _ _ _ _ _ _ (hcoc t) hb h02)

  have RC := fun (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) =>
    AlgebraicGeometry.SmallExtension.isFibreReading_operations_and_exists
      V ι f fk i U W hW
  have R : ∀ j : Fin 3, IsFibreReading V ι f fk i (𝒰.inter t) ((𝒰.comap i).inter t) (𝒰.comap_inter_le i t)
      ((X.presheaf.map (homOfLE (𝒰.inter_le_inter_face t j)).op).hom (δ (𝒰.face t j)))
      (((OModulePresheaf.unit fk).res ((𝒰.comap i).inter_le_inter_face t j)).comp
        ((LinearMap.proj (𝒰.face t j)).comp w)) := fun j =>
    (RC _ _ (𝒰.comap_inter_le i (𝒰.face t j))).2.2.2.2.1 _ _ _ _ (𝒰.inter_le_inter_face t j)
      ((𝒰.comap i).inter_le_inter_face t j) (𝒰.comap_inter_le i t) (hread (𝒰.face t j))
  obtain ⟨hzero, hadd, -, hneg, -, -⟩ := RC (𝒰.inter t) ((𝒰.comap i).inter t) (𝒰.comap_inter_le i t)
  have Rsum := hadd _ _ _ _ (hadd _ _ _ _ (R 0) (hneg _ _ (R 1))) (R 2)
  rw [← sub_eq_add_neg, hΔ] at Rsum
  have key := AlgebraicGeometry.SmallExtension.IsFibreReading.eq_of_isFibreReading_of_flat V ι hι f fk i hi
    (𝒰.inter t) (isAffineOpen_coverInter t) ((𝒰.comap i).inter t) (𝒰.comap_inter_le i t) 0 _ _ Rsum hzero
  have key' := congrArg (fun φ => φ ξ) key
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.zero_apply] at key'

  rw [OModulePresheaf.d_apply, Fin.sum_univ_three]
  have e0 : ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) = 1 := by norm_num
  have e1 : ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) = -1 := by norm_num
  have e2 : ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) = 1 := by
    rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]; norm_num
  rw [e0, e1, e2, one_zsmul, one_zsmul, neg_one_zsmul]
  exact key'

end PicDeformationCocycleExistence

open IsLocalRing AlgebraicGeometry.SmallExtension _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)

    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))

    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf) :
    ∃ w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1,
      IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w ∧
      ∀ ξ : Module.Dual (ResidueField B₁) V, (OModulePresheaf.unit fk).d (𝒰.comap i) 1 (w ξ) = 0 :=
  PicDeformationCocycleExistence.main π hπ hsmall hI V ι hι hιI f f₀ g hg fk i hi 𝒰 M τ φ₀
end S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.exists_isPicDeformationCocycle_of_cechTrivialisation
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)

    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))

    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (τ : Scheme.Modules.CechTrivialisation 𝒰 M)
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf) :
    ∃ w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1,
      IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w ∧
      ∀ ξ : Module.Dual (ResidueField B₁) V, (OModulePresheaf.unit fk).d (𝒰.comap i) 1 (w ξ) = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_exists_isPicDeformationCocycle_of_cechTrivialisation.solution
end
section

namespace FermatProofs.FibreReadingExistence

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u
open TensorProduct

theorem solution
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).obj W) :
    ∃ δ : Γ(X, U), (letI := algebraOfHom f U
      δ ∈ Ideal.map (algebraMap B₁ Γ(X, U)) (LinearMap.range ι)) ∧ IsFibreReading V ι f fk i U W hW δ w := by
  classical
  obtain rfl : W = i ⁻¹ᵁ U := le_antisymm hW hW'

  have hsurj : Function.Surjective (i.app U).hom := by
    have hi' : IsPullback i fk f (Spec.map (CommRingCat.ofHom (algebraMap B₁ (ResidueField B₁)))) := by
      rw [ResidueField.algebraMap_eq]; exact hi
    obtain ⟨-, hpo⟩ := Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback f fk i hi' U hU
    letI iA := f.sectionsAlgebra U
    letI iAk := fk.sectionsAlgebra (i ⁻¹ᵁ U)
    letI iT : Algebra Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) := (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    letI iB : Algebra B₁ Γ(Xk, i ⁻¹ᵁ U) :=
      ((algebraMap (ResidueField B₁) Γ(Xk, i ⁻¹ᵁ U)).comp (algebraMap B₁ (ResidueField B₁))).toAlgebra
    haveI : IsScalarTower B₁ (ResidueField B₁) Γ(Xk, i ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

    have htop : (Spec.map (CommRingCat.ofHom (residue B₁))).appLE ⊤ ⊤ le_top =
        (Spec.map (CommRingCat.ofHom (residue B₁))).appTop := Scheme.Hom.appLE_eq_app _
    have hsq : ∀ b : B₁, algebraMap Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) (algebraMap B₁ Γ(X, U) b) = algebraMap B₁ Γ(Xk, i ⁻¹ᵁ U) b := by
      intro b
      change (((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv ≫ f.appLE ⊤ U le_top) ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl).hom b =
        ((CommRingCat.ofHom (residue B₁) ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField B₁))).inv) ≫
          fk.appLE ⊤ (i ⁻¹ᵁ U) le_top).hom b
      congr 2
      rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← htop,
        Scheme.Hom.appLE_comp_appLE]
      congr 1
      have key : ∀ {g₁ g₂ : Xk ⟶ Spec (CommRingCat.of B₁)} (h : g₁ = g₂)
          (p₁ : i ⁻¹ᵁ U ≤ g₁ ⁻¹ᵁ ⊤) (p₂ : i ⁻¹ᵁ U ≤ g₂ ⁻¹ᵁ ⊤), g₁.appLE ⊤ (i ⁻¹ᵁ U) p₁ = g₂.appLE ⊤ (i ⁻¹ᵁ U) p₂ := by
        rintro g₁ _ rfl p₁ p₂; rfl
      exact key hi.w _ _
    haveI : IsScalarTower B₁ Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq (fun b => (hsq b).symm)
    have hP : Algebra.IsPushout B₁ (ResidueField B₁) Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) := hpo

    have key : ∀ z : ResidueField B₁ ⊗[B₁] Γ(X, U), ∃ s : Γ(X, U),
        algebraMap Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) s = Algebra.IsPushout.equiv B₁ (ResidueField B₁) Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul a s =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        refine ⟨algebraMap B₁ Γ(X, U) b * s, ?_⟩
        rw [Algebra.IsPushout.equiv_tmul, map_mul, hsq]
        rfl
      | add x y hx hy =>
        obtain ⟨s, hs⟩ := hx; obtain ⟨s', hs'⟩ := hy
        exact ⟨s + s', by rw [map_add, hs, hs', map_add]⟩
    intro y
    obtain ⟨s, hs⟩ := key ((Algebra.IsPushout.equiv B₁ (ResidueField B₁) Γ(X, U) Γ(Xk, i ⁻¹ᵁ U)).symm y)
    rw [AlgEquiv.apply_symm_apply] at hs
    refine ⟨s, ?_⟩
    rw [Scheme.Hom.app_eq_appLE]
    exact hs

  letI := algebraOfHom f U
  let bV := Module.finBasis (ResidueField B₁) V
  choose s hs using fun l : Fin (Module.finrank (ResidueField B₁) V) => hsurj (w (bV.dualBasis l))
  refine ⟨∑ l, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (bV l)) * s l, ?_, ?_⟩
  · exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (LinearMap.mem_range.mpr ⟨bV l, rfl⟩))
  · refine ⟨_, bV, s, rfl, fun ξ => ?_⟩
    conv_lhs => rw [← bV.dualBasis.sum_repr ξ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, bV.dualBasis_repr ξ l, hs l, OModulePresheaf.res_refl_apply]
end FibreReadingExistence
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.exists_mem_map_range_and_isFibreReading_of_isAffineOpen
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).obj W) :
    ∃ δ : Γ(X, U), (letI := algebraOfHom f U
      δ ∈ Ideal.map (algebraMap B₁ Γ(X, U)) (LinearMap.range ι)) ∧ IsFibreReading V ι f fk i U W hW δ w := by p2m_exact_reverting @_root_.FermatProofs.FibreReadingExistence.solution
end
section
namespace FermatProofs.FibreReadingZero

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

open scoped TensorProduct

universe u

theorem solution
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [Flat f]
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (δ : Γ(X, U)) (hδ : IsFibreReading V ι f fk i U W hW δ 0) :
    δ = 0 := by
  classical
  obtain rfl : W = i ⁻¹ᵁ U := le_antisymm hW hW'
  obtain ⟨n, v, s, hsum, hread⟩ := hδ

  letI iA : Algebra B₁ Γ(X, U) := f.sectionsAlgebra U
  letI iAk : Algebra (ResidueField B₁) Γ(Xk, i ⁻¹ᵁ U) := fk.sectionsAlgebra (i ⁻¹ᵁ U)
  letI iT : Algebra Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) := (i.appLE U (i ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  letI iB : Algebra B₁ Γ(Xk, i ⁻¹ᵁ U) :=
    ((algebraMap (ResidueField B₁) Γ(Xk, i ⁻¹ᵁ U)).comp (algebraMap B₁ (ResidueField B₁))).toAlgebra
  haveI : IsScalarTower B₁ (ResidueField B₁) Γ(Xk, i ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have htop : (Spec.map (CommRingCat.ofHom (residue B₁))).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (residue B₁))).appTop := Scheme.Hom.appLE_eq_app _
  have hsq : ∀ b : B₁, algebraMap Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) (algebraMap B₁ Γ(X, U) b) =
      algebraMap B₁ Γ(Xk, i ⁻¹ᵁ U) b := by
    intro b
    change (((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv ≫ f.appLE ⊤ U le_top) ≫ i.appLE U (i ⁻¹ᵁ U) le_rfl).hom b =
      ((CommRingCat.ofHom (residue B₁) ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField B₁))).inv) ≫
        fk.appLE ⊤ (i ⁻¹ᵁ U) le_top).hom b
    congr 2
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.ΓSpecIso_inv_naturality, Category.assoc, ← htop,
      Scheme.Hom.appLE_comp_appLE]
    congr 1
    have key : ∀ {g₁ g₂ : Xk ⟶ Spec (CommRingCat.of B₁)} (h : g₁ = g₂)
        (p₁ : i ⁻¹ᵁ U ≤ g₁ ⁻¹ᵁ ⊤) (p₂ : i ⁻¹ᵁ U ≤ g₂ ⁻¹ᵁ ⊤), g₁.appLE ⊤ (i ⁻¹ᵁ U) p₁ = g₂.appLE ⊤ (i ⁻¹ᵁ U) p₂ := by
      rintro g₁ _ rfl p₁ p₂; rfl
    exact key hi.w _ _
  haveI : IsScalarTower B₁ Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq (fun b => (hsq b).symm)
  have hi' : IsPullback i fk f (Spec.map (CommRingCat.ofHom (algebraMap B₁ (ResidueField B₁)))) := by
    rw [ResidueField.algebraMap_eq]; exact hi

  haveI hP : Algebra.IsPushout B₁ (ResidueField B₁) Γ(X, U) Γ(Xk, i ⁻¹ᵁ U) :=
    (Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback f fk i hi' U hU).2

  have hsum' : (∑ j, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (v j)) * s j) = δ := hsum
  have hread' : ∀ ξ : Module.Dual (ResidueField B₁) V,
      (∑ j, algebraMap (ResidueField B₁) (Xk.presheaf.obj (Opposite.op (i ⁻¹ᵁ U))) (ξ (v j)) * (i.app U).hom (s j)) = 0 := by
    intro ξ
    have h := hread ξ
    rw [LinearMap.zero_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h.symm
    rw [OModulePresheaf.res_refl_apply]
    rfl

  have h1 : ∀ ξ : Module.Dual (ResidueField B₁) V,
      (∑ j, ξ (v j) ⊗ₜ[B₁] s j : ResidueField B₁ ⊗[B₁] (X.presheaf.obj (Opposite.op U))) = 0 := by
    intro ξ
    apply (Algebra.IsPushout.equiv B₁ (ResidueField B₁) (X.presheaf.obj (Opposite.op U)) (Xk.presheaf.obj (Opposite.op (i ⁻¹ᵁ U)))).injective
    rw [map_zero, map_sum, ← hread' ξ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.IsPushout.equiv_tmul, Scheme.Hom.app_eq_appLE]
    rfl

  have h2 : ∀ (e : V) (ξ : Module.Dual (ResidueField B₁) V),
      (∑ j, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (ξ (v j) • e)) * s j) = 0 := by
    intro e ξ
    let Λ : ResidueField B₁ ⊗[B₁] (X.presheaf.obj (Opposite.op U)) →ₗ[B₁] (X.presheaf.obj (Opposite.op U)) :=
      TensorProduct.lift (LinearMap.mk₂ B₁ (fun (c : ResidueField B₁) (a : (X.presheaf.obj (Opposite.op U))) => algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (c • e)) * a)
        (fun c c' a => by simp only [add_smul, map_add, add_mul])
        (fun b c a => by
          rw [smul_assoc, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc])
        (fun c a a' => by simp only [mul_add])
        (fun b c a => by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]))
    have hΛ : ∀ c a, Λ (c ⊗ₜ a) = algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (c • e)) * a := fun c a => TensorProduct.lift.tmul _ _
    have h := congrArg Λ (h1 ξ)
    rw [map_sum, map_zero] at h
    simpa only [hΛ] using h

  let bV := Module.finBasis (ResidueField B₁) V
  have h3 : ∀ j, ι (v j) = ∑ l, ι (bV.dualBasis l (v j) • bV l) := fun j => by
    rw [← map_sum]
    congr 1
    simp only [bV.dualBasis_apply]
    exact (bV.sum_repr (v j)).symm
  calc δ = ∑ j, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (v j)) * s j := hsum'.symm
    _ = ∑ j, ∑ l, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (bV.dualBasis l (v j) • bV l)) * s j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h3, map_sum, Finset.sum_mul]
    _ = ∑ l, ∑ j, algebraMap B₁ (X.presheaf.obj (Opposite.op U)) (ι (bV.dualBasis l (v j) • bV l)) * s j := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun l _ => h2 (bV l) (bV.dualBasis l)

end FibreReadingZero
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.IsFibreReading.eq_zero_of_isFibreReading_zero_of_flat
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [Flat f]
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (δ : Γ(X, U)) (hδ : IsFibreReading V ι f fk i U W hW δ 0) :
    δ = 0 := by p2m_exact_reverting @_root_.FermatProofs.FibreReadingZero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_forall_transition_eq_mul_mul

set_option autoImplicit false

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace L4Asm

variable {Y : Scheme.{u}}

theorem opHom_eq {A B : (Y.Opens)ᵒᵖ} (f g : A ⟶ B) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

theorem presheaf_map_eq {A B : (Y.Opens)ᵒᵖ} (f g : A ⟶ B) : Y.presheaf.map f = Y.presheaf.map g := by
  rw [opHom_eq f g]

noncomputable def secOf (W : Y.Opens) (r : Γ(Y, W)) :
    (SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk
    (fun V => (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv r))
    (fun V V' f => by
      change ((W : Scheme.{u}).presheaf.map f) (((W : Scheme.{u}).presheaf.map _) _) =
        ((W : Scheme.{u}).presheaf.map _) _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl)

theorem secOf_val (W : Y.Opens) (r : Γ(Y, W)) (V : ((W : Scheme.{u}).Opens)ᵒᵖ) :
    (secOf W r).val V = (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv r) := rfl

noncomputable def mulHom (W : Y.Opens) (r : Γ(Y, W)) :
    SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ⟶ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf :=
  (SheafOfModules.unit ((W : Scheme.{u}).ringCatSheaf)).unitHomEquiv.symm (secOf W r)

theorem mulHom_app (W : Y.Opens) (r : Γ(Y, W)) (V : ((W : Scheme.{u}).Opens)ᵒᵖ)
    (x : (W : Scheme.{u}).presheaf.obj V) :
    ((mulHom W r).val.app V).hom x =
      x * (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv r) := rfl

theorem secOf_val_mul (W : Y.Opens) (r r' : Γ(Y, W)) (V : ((W : Scheme.{u}).Opens)ᵒᵖ) :
    (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv r) *
      (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv r') =
    (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := V.unop))).op (W.topIso.inv (r * r')) := by
  rw [← map_mul, ← map_mul]

theorem mulHom_comp (W : Y.Opens) (r r' : Γ(Y, W)) (h : r * r' = 1) :
    mulHom W r ≫ mulHom W r' = 𝟙 _ := by
  apply (SheafOfModules.unit ((W : Scheme.{u}).ringCatSheaf)).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro V
  change ((mulHom W r').val.app V).hom (((mulHom W r).val.app V).hom (1 : (W : Scheme.{u}).presheaf.obj V)) =
    (1 : (W : Scheme.{u}).presheaf.obj V)
  rw [mulHom_app, mulHom_app, one_mul, secOf_val_mul, h, map_one, map_one]

noncomputable def mulIso (W : Y.Opens) (r r' : Γ(Y, W)) (h : r * r' = 1) :
    SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf where
  hom := mulHom W r
  inv := mulHom W r'
  hom_inv_id := mulHom_comp W r r' h
  inv_hom_id := mulHom_comp W r' r (by rw [mul_comm]; exact h)

noncomputable abbrev UMod (W : Y.Opens) : (W : Scheme.{u}).Modules := SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf

noncomputable def mulIsoM (W : Y.Opens) (r r' : Γ(Y, W)) (h : r * r' = 1) : UMod W ≅ UMod W where
  hom := (mulIso W r r' h).hom
  inv := (mulIso W r r' h).inv
  hom_inv_id := (mulIso W r r' h).hom_inv_id
  inv_hom_id := (mulIso W r r' h).inv_hom_id

theorem unitAutSection_mulIso (W : Y.Opens) (r r' : Γ(Y, W)) (h : r * r' = 1) :
    Scheme.Modules.unitAutSection W (mulIsoM W r r' h) = r := by
  unfold Scheme.Modules.unitAutSection
  change W.topIso.hom (((mulHom W r).val.app (op ⊤)).hom (1 : (W : Scheme.{u}).presheaf.obj (op ⊤))) = r
  rw [mulHom_app, one_mul]
  have : (W : Scheme.{u}).presheaf.map (homOfLE (le_top (a := (⊤ : (W : Scheme.{u}).Opens)))).op = 𝟙 _ := by
    rw [← (W : Scheme.{u}).presheaf.map_id]; exact presheaf_map_eq _ _
  rw [this]
  exact W.topIso.inv_hom_id_apply r

theorem presheaf_map_map_map_map_eq_map {A B C D E : (Y.Opens)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c' : C ⟶ D) (d : D ⟶ E) (e : A ⟶ E)
    (x : Y.presheaf.obj A) :
    (Y.presheaf.map d).hom ((Y.presheaf.map c').hom ((Y.presheaf.map b).hom ((Y.presheaf.map a).hom x))) =
      (Y.presheaf.map e).hom x := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, presheaf_map_eq _ e]

theorem unitAutSection_conj_mulIso {W W' : Y.Opens} (hle : W' ≤ W) (r r' : Γ(Y, W)) (h : r * r' = 1) :
    Scheme.Modules.unitAutSection W'
      ((Scheme.Modules.pullbackUnitIso (Y.homOfLE hle)).symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE hle)).mapIso (mulIsoM W r r' h) ≪≫
        Scheme.Modules.pullbackUnitIso (Y.homOfLE hle)) =
      (Y.presheaf.map (homOfLE hle).op).hom r := by
  unfold Scheme.Modules.unitAutSection
  rw [Scheme.Modules.pullbackUnitIso_conj_app_top_one_eq_appTop]
  change W'.topIso.hom ((Y.homOfLE hle).appTop.hom (((mulHom W r).val.app (op ⊤)).hom
    (1 : (W : Scheme.{u}).presheaf.obj (op ⊤)))) = _
  rw [mulHom_app, one_mul, Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_inv,
    Scheme.Opens.toScheme_presheaf_map]
  exact presheaf_map_map_map_map_eq_map _ _ _ _ _ r

end L4Asm

open L4Asm in
theorem solution
    {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules}
    (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    (c c' : ∀ a : 𝒱.ι, Γ(Y, 𝒱.U a)) (hc : ∀ a : 𝒱.ι, c a * c' a = 1) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒱 𝓜,
      (∀ a : 𝒱.ι, Scheme.Modules.unitAutSection (𝒱.U a) ((τ a).symm ≪≫ τ' a) = c a) ∧
      ∀ s : 𝒱.Idx 1,
        τ'.transition s = τ.transition s *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 0)).op).hom (c' (s.1 0)) *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 1)).op).hom (c (s.1 1)) := by
  classical
  have UM : ∀ (W : Y.Opens) (e e' : UMod W ≅ UMod W), Scheme.Modules.unitAutSection W (e ≪≫ e') =
      Scheme.Modules.unitAutSection W e * Scheme.Modules.unitAutSection W e' :=
    fun W e e' => (Scheme.Modules.unitAutSection_trans_and_unitAutSection_refl W).1 e e'
  have UR : ∀ (W : Y.Opens), Scheme.Modules.unitAutSection W (Iso.refl (UMod W)) = 1 :=
    fun W => (Scheme.Modules.unitAutSection_trans_and_unitAutSection_refl W).2
  let m : ∀ a : 𝒱.ι, UMod (𝒱.U a) ≅ UMod (𝒱.U a) := fun a => mulIsoM (𝒱.U a) (c a) (c' a) (hc a)

  let M : ∀ (a : 𝒱.ι) {W : Y.Opens} (h : W ≤ 𝒱.U a), UMod W ≅ UMod W :=
    fun a W h => (Scheme.Modules.pullbackUnitIso (Y.homOfLE h)).symm ≪≫
      (Scheme.Modules.pullback (Y.homOfLE h)).mapIso (m a) ≪≫ Scheme.Modules.pullbackUnitIso (Y.homOfLE h)
  refine ⟨fun a => τ a ≪≫ m a, fun a => ?_, fun s => ?_⟩
  · exact (congrArg (Scheme.Modules.unitAutSection (𝒱.U a)) (Iso.symm_self_id_assoc (τ a) (m a))).trans
      (unitAutSection_mulIso _ _ _ _)
  · have key : ∀ (a : 𝒱.ι) {W : Y.Opens} (h : W ≤ 𝒱.U a),
        Scheme.Modules.CechTrivialisation.restrict (𝒱 := 𝒱) (𝓜 := 𝓜) (fun a => τ a ≪≫ m a) h =
          τ.restrict h ≪≫ M a h := by
      intro a W h
      apply Iso.ext
      simp only [Scheme.Modules.CechTrivialisation.restrict, M, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.mapIso_trans, Category.assoc, Iso.hom_inv_id_assoc]
    have hM : ∀ (a : 𝒱.ι) {W : Y.Opens} (h : W ≤ 𝒱.U a),
        Scheme.Modules.unitAutSection W (M a h) = (Y.presheaf.map (homOfLE h).op).hom (c a) :=
      fun a W h => unitAutSection_conj_mulIso h (c a) (c' a) (hc a)
    have hMs : ∀ (a : 𝒱.ι) {W : Y.Opens} (h : W ≤ 𝒱.U a),
        Scheme.Modules.unitAutSection W (M a h).symm = (Y.presheaf.map (homOfLE h).op).hom (c' a) := by
      intro a W h
      have h1 : Scheme.Modules.unitAutSection W (M a h).symm * Scheme.Modules.unitAutSection W (M a h) = 1 :=
        (UM W (M a h).symm (M a h)).symm.trans
          ((congrArg (Scheme.Modules.unitAutSection W) (Iso.symm_self_id (M a h))).trans (UR W))
      have h2 : (Y.presheaf.map (homOfLE h).op).hom (c a) * (Y.presheaf.map (homOfLE h).op).hom (c' a) = 1 := by
        rw [← map_mul, hc, map_one]
      rw [hM] at h1
      calc Scheme.Modules.unitAutSection W (M a h).symm
          = Scheme.Modules.unitAutSection W (M a h).symm *
              ((Y.presheaf.map (homOfLE h).op).hom (c a) * (Y.presheaf.map (homOfLE h).op).hom (c' a)) := by
            rw [h2, mul_one]
        _ = (Y.presheaf.map (homOfLE h).op).hom (c' a) := by rw [← mul_assoc, h1, one_mul]
    show Scheme.Modules.unitAutSection (𝒱.inter s)
        ((Scheme.Modules.CechTrivialisation.restrict (fun a => τ a ≪≫ m a) (𝒱.inter_le s 0)).symm ≪≫
          Scheme.Modules.CechTrivialisation.restrict (fun a => τ a ≪≫ m a) (𝒱.inter_le s 1)) = _
    rw [key, key]
    show _ = Scheme.Modules.unitAutSection (𝒱.inter s)
        ((τ.restrict (𝒱.inter_le s 0)).symm ≪≫ τ.restrict (𝒱.inter_le s 1)) * _ * _
    have e1 : (τ.restrict (𝒱.inter_le s 0) ≪≫ M (s.1 0) (𝒱.inter_le s 0)).symm ≪≫
          (τ.restrict (𝒱.inter_le s 1) ≪≫ M (s.1 1) (𝒱.inter_le s 1)) =
        (M (s.1 0) (𝒱.inter_le s 0)).symm ≪≫
          (((τ.restrict (𝒱.inter_le s 0)).symm ≪≫ τ.restrict (𝒱.inter_le s 1)) ≪≫ M (s.1 1) (𝒱.inter_le s 1)) := by
      apply Iso.ext; rfl
    calc Scheme.Modules.unitAutSection (𝒱.inter s)
          ((τ.restrict (𝒱.inter_le s 0) ≪≫ M (s.1 0) (𝒱.inter_le s 0)).symm ≪≫
            (τ.restrict (𝒱.inter_le s 1) ≪≫ M (s.1 1) (𝒱.inter_le s 1)))
        = Scheme.Modules.unitAutSection (𝒱.inter s) ((M (s.1 0) (𝒱.inter_le s 0)).symm ≪≫
            (((τ.restrict (𝒱.inter_le s 0)).symm ≪≫ τ.restrict (𝒱.inter_le s 1)) ≪≫ M (s.1 1) (𝒱.inter_le s 1))) :=
          congrArg _ e1
      _ = Scheme.Modules.unitAutSection (𝒱.inter s) (M (s.1 0) (𝒱.inter_le s 0)).symm *
            (Scheme.Modules.unitAutSection (𝒱.inter s)
                ((τ.restrict (𝒱.inter_le s 0)).symm ≪≫ τ.restrict (𝒱.inter_le s 1)) *
              Scheme.Modules.unitAutSection (𝒱.inter s) (M (s.1 1) (𝒱.inter_le s 1))) := by
          refine (UM _ _ _).trans ?_
          exact congrArg _ (UM _ _ _)
      _ = _ := by rw [hMs, hM]; ring
end S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_forall_transition_eq_mul_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory Opposite AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.CechTrivialisation.exists_forall_transition_eq_mul_mul
    {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules}
    (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    (c c' : ∀ a : 𝒱.ι, Γ(Y, 𝒱.U a)) (hc : ∀ a : 𝒱.ι, c a * c' a = 1) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒱 𝓜,
      (∀ a : 𝒱.ι, Scheme.Modules.unitAutSection (𝒱.U a) ((τ a).symm ≪≫ τ' a) = c a) ∧
      ∀ s : 𝒱.Idx 1,
        τ'.transition s = τ.transition s *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 0)).op).hom (c' (s.1 0)) *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 1)).op).hom (c (s.1 1)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_CechTrivialisation_exists_forall_transition_eq_mul_mul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover"

universe u

namespace D2Asm

open Opposite

def sing {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (a : 𝒰.ι) : 𝒰.Idx 0 :=
  ⟨fun _ => a, fun x y h => by exfalso; have hx := x.2; have hy := y.2; have := Fin.lt_def.mp h; omega⟩

theorem inter_sing {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (a : 𝒰.ι) : 𝒰.inter (sing 𝒰 a) = 𝒰.U a :=
  le_antisymm (𝒰.inter_le (sing 𝒰 a) 0) (le_iInf fun _ => le_rfl)

theorem inter_idx0 {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (s₀ : 𝒰.Idx 0) : 𝒰.inter s₀ = 𝒰.U (s₀.1 0) :=
  le_antisymm (𝒰.inter_le s₀ 0) (le_iInf fun j => by
    have hj : j = 0 := Fin.ext (by have := j.2; omega)
    rw [hj])

theorem face_one_zero {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (s : 𝒰.Idx 1) :
    𝒰.face s 0 = sing 𝒰 (s.1 1) := by
  apply Subtype.ext; funext j
  have hj : j = 0 := Fin.ext (by have := j.2; omega)
  subst hj; rfl

theorem face_one_one {X : Scheme.{u}} (𝒰 : X.OrderedAffineCover) (s : 𝒰.Idx 1) :
    𝒰.face s 1 = sing 𝒰 (s.1 0) := by
  apply Subtype.ext; funext j
  have hj : j = 0 := Fin.ext (by have := j.2; omega)
  subst hj; rfl

section RC
variable {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
variable (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ιJ : V →ₗ[B₁] B₁)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
variable {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X)

theorem rc_add (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ₁ δ₂ : Γ(X, U))
    (w₁ w₂ : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (h₁ : IsFibreReading V ιJ f fk i U W hW δ₁ w₁) (h₂ : IsFibreReading V ιJ f fk i U W hW δ₂ w₂) :
    IsFibreReading V ιJ f fk i U W hW (δ₁ + δ₂) (w₁ + w₂) := by
  letI := algebraOfHom f U
  obtain ⟨n, v, t, ht, hw⟩ := h₁
  obtain ⟨m, v', t', ht', hw'⟩ := h₂
  refine ⟨n + m, Fin.append v v', Fin.append t t', ?_, fun ξ => ?_⟩
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rw [ht, ht']
  · rw [LinearMap.add_apply, hw ξ, hw' ξ, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

theorem rc_neg (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ : Γ(X, U))
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (h : IsFibreReading V ιJ f fk i U W hW δ w) :
    IsFibreReading V ιJ f fk i U W hW (-δ) (-w) := by
  letI := algebraOfHom f U
  obtain ⟨n, v, t, ht, hw⟩ := h
  refine ⟨n, v, fun j => - t j, ?_, fun ξ => ?_⟩
  · rw [← ht, ← Finset.sum_neg_distrib]; congr 1; ext j; ring
  · rw [LinearMap.neg_apply, hw ξ, ← Finset.sum_neg_distrib]
    congr 1; ext j
    show -(ξ (v j) • (OModulePresheaf.unit fk).res hW ((i.app U).hom (t j))) =
      ξ (v j) • (OModulePresheaf.unit fk).res hW ((i.app U).hom (-t j))
    have e : (i.app U).hom (-t j) = -((i.app U).hom (t j)) := map_neg _ _
    rw [e, ← smul_neg]
    congr 1
    exact (((OModulePresheaf.unit fk).res hW).map_neg _).symm

theorem rc_mul_eq_zero (hJ : ∀ v v' : V, ιJ v * ιJ v' = 0)
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ₁ δ₂ : Γ(X, U))
    (w₁ w₂ : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (h₁ : IsFibreReading V ιJ f fk i U W hW δ₁ w₁) (h₂ : IsFibreReading V ιJ f fk i U W hW δ₂ w₂) :
    δ₁ * δ₂ = 0 := by
  letI := algebraOfHom f U
  obtain ⟨n, v, t, ht, -⟩ := h₁
  obtain ⟨m, v', t', ht', -⟩ := h₂
  rw [← ht, ← ht', Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  calc algebraMap B₁ Γ(X, U) (ιJ (v j)) * t j * (algebraMap B₁ Γ(X, U) (ιJ (v' l)) * t' l)
      = algebraMap B₁ Γ(X, U) (ιJ (v j) * ιJ (v' l)) * (t j * t' l) := by rw [map_mul]; ring
    _ = 0 := by rw [hJ, map_zero, zero_mul]

theorem rc_res (U U' : X.Opens) (hU : U' ≤ U) (W W' : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hWW : W' ≤ W)
    (hW' : W' ≤ i ⁻¹ᵁ U') (δ : Γ(X, U))
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (h : IsFibreReading V ιJ f fk i U W hW δ w) :
    IsFibreReading V ιJ f fk i U' W' hW' ((X.presheaf.map (homOfLE hU).op).hom δ)
      (((OModulePresheaf.unit fk).res hWW).comp w) := by
  letI := algebraOfHom f U
  letI := algebraOfHom f U'
  obtain ⟨n, v, t, ht, hw⟩ := h
  refine ⟨n, v, fun j => (X.presheaf.map (homOfLE hU).op).hom (t j), ?_, fun ξ => ?_⟩
  · rw [← ht, map_sum]
    congr 1; ext j
    rw [map_mul]
    congr 1
    exact ((restrictAlgHom f hU).commutes (ιJ (v j))).symm
  · rw [LinearMap.comp_apply, hw ξ, map_sum]
    congr 1; ext j
    rw [LinearMap.map_smul]
    congr 1

    change (Xk.presheaf.map (homOfLE hWW).op).hom ((Xk.presheaf.map (homOfLE hW).op).hom ((i.app U).hom (t j))) =
      (Xk.presheaf.map (homOfLE hW').op).hom ((i.app U').hom ((X.presheaf.map (homOfLE hU).op).hom (t j)))
    have h₃ : i ⁻¹ᵁ U' ≤ i ⁻¹ᵁ U := fun x hx => hU hx
    have e1 : (i.app U').hom ((X.presheaf.map (homOfLE hU).op).hom (t j)) =
        (Xk.presheaf.map ((TopologicalSpace.Opens.map i.base).map (homOfLE hU)).op).hom ((i.app U).hom (t j)) := by
      have := congrArg (fun φ => φ.hom (t j)) (i.naturality (homOfLE hU).op)
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
      exact this
    rw [e1]
    change (OModulePresheaf.unit fk).res hWW ((OModulePresheaf.unit fk).res hW ((i.app U).hom (t j))) =
      (OModulePresheaf.unit fk).res hW' ((OModulePresheaf.unit fk).res h₃ ((i.app U).hom (t j)))
    rw [OModulePresheaf.res_res, OModulePresheaf.res_res]

end RC

end D2Asm

open D2Asm in
theorem solution
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)

    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))

    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w)
    (hcob : ∀ ξ : Module.Dual (ResidueField B₁) V,
      w ξ ∈ LinearMap.range ((OModulePresheaf.unit fk).d (𝒰.comap i) 0)) :
    Nonempty (M ≅ SheafOfModules.unit X.ringCatSheaf) := by
  classical
  obtain ⟨τ, e, e', hee', -, hread⟩ := hw
  set k := ResidueField B₁

  have hJ2 : ∀ v v' : V, ι v * ι v' = 0 := by
    intro v v'
    have hv : ι v ∈ RingHom.ker π := by
      have : ι v ∈ LinearMap.range ι := ⟨v, rfl⟩
      rw [hιI] at this; exact this
    have hv' : ι v' ∈ maximalIdeal B₁ := by
      have : ι v' ∈ LinearMap.range ι := ⟨v', rfl⟩
      rw [hιI] at this; exact hI this
    have := Ideal.mul_mem_mul hv hv'
    rw [hsmall] at this
    exact (Submodule.mem_bot B₁).mp this

  obtain ⟨τ₁, -, hτ₁⟩ := τ.exists_forall_transition_eq_mul_mul e e' hee'
  have hread₁ : ∀ s : 𝒰.Idx 1, IsFibreReading V ι f fk i (𝒰.inter s) ((𝒰.comap i).inter s) (𝒰.comap_inter_le i s)
      (τ₁.transition s - 1) ((LinearMap.proj s).comp w) := fun s => by
    rw [hτ₁]; exact hread s

  obtain ⟨θ, hθ⟩ : ∃ θ : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 0,
      ∀ ξ, (OModulePresheaf.unit fk).d (𝒰.comap i) 0 (θ ξ) = w ξ := by
    let d0 := (OModulePresheaf.unit fk).d (𝒰.comap i) 0
    obtain ⟨θ, hθ⟩ := Module.projective_lifting_property d0.rangeRestrict
      (LinearMap.codRestrict (LinearMap.range d0) w hcob) (LinearMap.surjective_rangeRestrict d0)
    exact ⟨θ, fun ξ => congrArg Subtype.val (LinearMap.congr_fun hθ ξ)⟩

  have hε : ∀ s₀ : 𝒰.Idx 0, ∃ ε : Γ(X, 𝒰.inter s₀),
      IsFibreReading V ι f fk i (𝒰.inter s₀) ((𝒰.comap i).inter s₀) (𝒰.comap_inter_le i s₀) ε
        ((LinearMap.proj s₀).comp θ) := fun s₀ => by
    obtain ⟨ε, -, hε⟩ := exists_mem_map_range_and_isFibreReading_of_isAffineOpen V ι f fk i hi _
      (by rw [inter_idx0]; exact 𝒰.isAffineOpen _) _ (𝒰.comap_inter_le i s₀) (𝒰.le_comap_inter i s₀)
      ((LinearMap.proj s₀).comp θ)
    exact ⟨ε, hε⟩
  choose ε hε using hε
  have hUle : ∀ a : 𝒰.ι, 𝒰.U a ≤ 𝒰.inter (sing 𝒰 a) := fun a => le_iInf fun _ => le_rfl
  let c : ∀ a : 𝒰.ι, Γ(X, 𝒰.U a) := fun a => 1 - (X.presheaf.map (homOfLE (hUle a)).op).hom (ε (sing 𝒰 a))
  let c' : ∀ a : 𝒰.ι, Γ(X, 𝒰.U a) := fun a => 1 + (X.presheaf.map (homOfLE (hUle a)).op).hom (ε (sing 𝒰 a))
  have hcc' : ∀ a, c a * c' a = 1 := by
    intro a
    have hsq : ε (sing 𝒰 a) * ε (sing 𝒰 a) = 0 :=
      rc_mul_eq_zero V ι f fk i hJ2 _ _ _ _ _ _ _ (hε (sing 𝒰 a)) (hε (sing 𝒰 a))
    have : (X.presheaf.map (homOfLE (hUle a)).op).hom (ε (sing 𝒰 a)) *
        (X.presheaf.map (homOfLE (hUle a)).op).hom (ε (sing 𝒰 a)) = 0 := by
      rw [← map_mul, hsq, map_zero]
    simp only [c, c']
    linear_combination (-1 : Γ(X, 𝒰.U a)) * this
  obtain ⟨τ₂, -, hτ₂⟩ := τ₁.exists_forall_transition_eq_mul_mul c c' hcc'

  haveI : IsSeparated (terminal.from X) := by rw [← terminal.comp_from f]; infer_instance
  haveI : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  have isAffineOpen_coverInter : ∀ s : 𝒰.Idx 1, IsAffineOpen (𝒰.inter s) := fun s =>
    IsAffineOpen.iInf (fun j => 𝒰.isAffineOpen (s.1 j))

  have res_idx : ∀ {s₀ s₀' : 𝒰.Idx 0} (hs : s₀ = s₀') (x : ∀ s₀ : 𝒰.Idx 0, (OModulePresheaf.unit fk).obj ((𝒰.comap i).inter s₀))
      {W : Xk.Opens} (p : W ≤ (𝒰.comap i).inter s₀) (p' : W ≤ (𝒰.comap i).inter s₀'),
      (OModulePresheaf.unit fk).res p (x s₀) = (OModulePresheaf.unit fk).res p' (x s₀') := by
    intro s₀ s₀' hs; subst hs; intro x W p p'; rfl
  have htriv : ∀ s : 𝒰.Idx 1, τ₂.transition s = 1 := by
    intro s
    rw [hτ₂ s]

    have ha : 𝒰.inter s ≤ 𝒰.inter (sing 𝒰 (s.1 0)) := (𝒰.inter_le s 0).trans (hUle (s.1 0))
    have hb : 𝒰.inter s ≤ 𝒰.inter (sing 𝒰 (s.1 1)) := (𝒰.inter_le s 1).trans (hUle (s.1 1))
    have hak : (𝒰.comap i).inter s ≤ (𝒰.comap i).inter (sing 𝒰 (s.1 0)) :=
      le_iInf fun _ => (𝒰.comap i).inter_le s 0
    have hbk : (𝒰.comap i).inter s ≤ (𝒰.comap i).inter (sing 𝒰 (s.1 1)) :=
      le_iInf fun _ => (𝒰.comap i).inter_le s 1
    set εa := (X.presheaf.map (homOfLE ha).op).hom (ε (sing 𝒰 (s.1 0))) with hεa
    set εb := (X.presheaf.map (homOfLE hb).op).hom (ε (sing 𝒰 (s.1 1))) with hεb
    set t := τ₁.transition s with ht

    have hA : (X.presheaf.map (homOfLE (𝒰.inter_le s 0)).op).hom (c' (s.1 0)) = 1 + εa := by
      simp only [c', map_add, map_one, hεa]
      congr 1
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have hB : (X.presheaf.map (homOfLE (𝒰.inter_le s 1)).op).hom (c (s.1 1)) = 1 - εb := by
      simp only [c, map_sub, map_one, hεb]
      congr 1
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [hA, hB]

    have Rδ := hread₁ s
    have Ra : IsFibreReading V ι f fk i (𝒰.inter s) ((𝒰.comap i).inter s) (𝒰.comap_inter_le i s) εa
        (((OModulePresheaf.unit fk).res hak).comp ((LinearMap.proj (sing 𝒰 (s.1 0))).comp θ)) :=
      rc_res V ι f fk i _ _ ha _ _ _ hak _ _ _ (hε (sing 𝒰 (s.1 0)))
    have Rb : IsFibreReading V ι f fk i (𝒰.inter s) ((𝒰.comap i).inter s) (𝒰.comap_inter_le i s) εb
        (((OModulePresheaf.unit fk).res hbk).comp ((LinearMap.proj (sing 𝒰 (s.1 1))).comp θ)) :=
      rc_res V ι f fk i _ _ hb _ _ _ hbk _ _ _ (hε (sing 𝒰 (s.1 1)))

    have p1 : (t - 1) * εa = 0 := rc_mul_eq_zero V ι f fk i hJ2 _ _ _ _ _ _ _ Rδ Ra
    have p2 : (t - 1) * εb = 0 := rc_mul_eq_zero V ι f fk i hJ2 _ _ _ _ _ _ _ Rδ Rb
    have p3 : εa * εb = 0 := rc_mul_eq_zero V ι f fk i hJ2 _ _ _ _ _ _ _ Ra Rb
    have hD : t * (1 + εa) * (1 - εb) - 1 = (t - 1) + εa - εb := by
      linear_combination p1 - p2 - t * p3

    have Rsum := rc_add V ι f fk i _ _ _ _ _ _ _ (rc_add V ι f fk i _ _ _ _ _ _ _ Rδ Ra)
      (rc_neg V ι f fk i _ _ _ _ _ Rb)
    have hW0 : (LinearMap.proj s).comp w +
        ((OModulePresheaf.unit fk).res hak).comp ((LinearMap.proj (sing 𝒰 (s.1 0))).comp θ) +
        -(((OModulePresheaf.unit fk).res hbk).comp ((LinearMap.proj (sing 𝒰 (s.1 1))).comp θ)) = 0 := by
      ext ξ
      have hθs : (w ξ) s = ((OModulePresheaf.unit fk).d (𝒰.comap i) 0 (θ ξ)) s := (congrFun (hθ ξ) s).symm
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.zero_apply]
      erw [hθs]
      rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      have hf0 : (𝒰.comap i).face s 0 = sing 𝒰 (s.1 1) := face_one_zero 𝒰 s
      have hf1 : (𝒰.comap i).face s 1 = sing 𝒰 (s.1 0) := face_one_one 𝒰 s
      rw [res_idx hf0 (θ ξ) _ hbk, res_idx hf1 (θ ξ) _ hak]
      first
        | module
        | (norm_num; abel)
        | (simp only [neg_one_smul, Int.cast_neg, Int.cast_one, neg_smul, one_smul]; abel)
        | (simp; abel)
    rw [hW0, ← sub_eq_add_neg] at Rsum
    have hD0 : t * (1 + εa) * (1 - εb) - 1 = 0 := by
      rw [hD]
      exact IsFibreReading.eq_zero_of_isFibreReading_zero_of_flat V ι hι f fk i hi _ (isAffineOpen_coverInter s) _
        (𝒰.comap_inter_le i s) (𝒰.le_comap_inter i s) _ Rsum
    exact sub_eq_zero.mp hD0
  exact τ₂.nonempty_iso_unit_of_forall_transition_eq_one htriv
end S_AlgebraicGeometry_SmallExtension_nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb
attribute [-simp] AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing AlgebraicGeometry.SmallExtension
  Scheme.TwoAffineOpenCover

universe u

theorem AlgebraicGeometry.SmallExtension.nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
    {B₁ B₀ : Type u} [CommRing B₁] [IsLocalRing B₁] [CommRing B₀]
    (π : B₁ →+* B₀) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * maximalIdeal B₁ = ⊥) (hI : RingHom.ker π ≤ maximalIdeal B₁)

    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    (hιI : LinearMap.range ι = Submodule.restrictScalars B₁ (RingHom.ker π))

    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [IsSeparated f] [Flat f]
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (CommRingCat.of B₀)) (g : X₀ ⟶ X) [IsAffineHom g]
    (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom π)))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X) [IsAffineHom i]
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules) (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w)
    (hcob : ∀ ξ : Module.Dual (ResidueField B₁) V,
      w ξ ∈ LinearMap.range ((OModulePresheaf.unit fk).d (𝒰.comap i) 0)) :
    Nonempty (M ≅ SheafOfModules.unit X.ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_SmallExtension_isPicDeformationCocycle_of_iso

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace PicDefIso

variable {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝓜 𝓜' : Y.Modules}

noncomputable def transport (e : 𝓜' ≅ 𝓜) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) :
    Scheme.Modules.CechTrivialisation 𝒱 𝓜' :=
  fun a => (Scheme.Modules.pullback (𝒱.U a).ι).mapIso e ≪≫ τ a

theorem transport_restrict (e : 𝓜' ≅ 𝓜) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    (transport e τ).restrict h = (Scheme.Modules.pullback W.ι).mapIso e ≪≫ τ.restrict h := by
  apply Iso.ext
  simp only [transport, Scheme.Modules.CechTrivialisation.restrict, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, NatTrans.naturality_assoc, Functor.comp_map]
  simp

theorem transport_transition (e : 𝓜' ≅ 𝓜) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) (s : 𝒱.Idx 1) :
    (transport e τ).transition s = τ.transition s := by
  simp only [Scheme.Modules.CechTrivialisation.transition, transport_restrict]
  congr 1
  apply Iso.ext
  change ((τ.restrict (𝒱.inter_le s 0)).inv ≫ ((Scheme.Modules.pullback (𝒱.inter s).ι).mapIso e).inv) ≫
      ((Scheme.Modules.pullback (𝒱.inter s).ι).mapIso e).hom ≫ (τ.restrict (𝒱.inter_le s 1)).hom =
    (τ.restrict (𝒱.inter_le s 0)).inv ≫ (τ.restrict (𝒱.inter_le s 1)).hom
  simp

theorem transport_comap_hom (e : 𝓜' ≅ 𝓜) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    {Y' : Scheme.{u}} (h : Y' ⟶ Y) [IsAffineHom h] (a : 𝒱.ι) :
    ((transport e τ).comap h a).hom =
      (Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback (h ⁻¹ᵁ 𝒱.U a).ι).map e.hom ≫ (τ.comap h a).hom := by
  change ((Scheme.Modules.pullbackComp (h ⁻¹ᵁ 𝒱.U a).ι h).app 𝓜').hom ≫
      ((Scheme.Modules.pullbackCongr (morphismRestrict_ι h (𝒱.U a)).symm).app 𝓜').hom ≫
      ((Scheme.Modules.pullbackComp (h ∣_ 𝒱.U a) (𝒱.U a).ι).app 𝓜').inv ≫
      (Scheme.Modules.pullback (h ∣_ 𝒱.U a)).map
        (((Scheme.Modules.pullback (𝒱.U a).ι).mapIso e).hom ≫ (τ a).hom) ≫
      (Scheme.Modules.pullbackUnitIso (h ∣_ 𝒱.U a)).hom =
    (Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback (h ⁻¹ᵁ 𝒱.U a).ι).map e.hom ≫
      ((Scheme.Modules.pullbackComp (h ⁻¹ᵁ 𝒱.U a).ι h).app 𝓜).hom ≫
      ((Scheme.Modules.pullbackCongr (morphismRestrict_ι h (𝒱.U a)).symm).app 𝓜).hom ≫
      ((Scheme.Modules.pullbackComp (h ∣_ 𝒱.U a) (𝒱.U a).ι).app 𝓜).inv ≫
      (Scheme.Modules.pullback (h ∣_ 𝒱.U a)).map (τ a).hom ≫
      (Scheme.Modules.pullbackUnitIso (h ∣_ 𝒱.U a)).hom
  simp only [Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, NatTrans.naturality_assoc]
  simp only [Functor.comp_map, Functor.map_comp]
  erw [Category.assoc ((Scheme.Modules.pullback (h ∣_ 𝒱.U a)).map ((Scheme.Modules.pullback (𝒱.U a).ι).map e.hom))
    ((Scheme.Modules.pullback (h ∣_ 𝒱.U a)).map (τ a).hom) (Scheme.Modules.pullbackUnitIso (h ∣_ 𝒱.U a)).hom]

theorem transport_comap (e : 𝓜' ≅ 𝓜) (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    {Y' : Scheme.{u}} (h : Y' ⟶ Y) [IsAffineHom h] (a : 𝒱.ι) :
    (transport e τ).comap h a =
      (Scheme.Modules.pullback ((𝒱.comap h).U a).ι).mapIso ((Scheme.Modules.pullback h).mapIso e) ≪≫ τ.comap h a :=
  Iso.ext (transport_comap_hom e τ h a)

end PicDefIso

open PicDefIso in
theorem solution
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X₀ Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X) [IsAffineHom i]
    (g : X₀ ⟶ X) [IsAffineHom g]
    (𝒰 : X.OrderedAffineCover)
    {M M' : X.Modules} (e : M ≅ M')
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M'
      ((Scheme.Modules.pullback g).mapIso e.symm ≪≫ φ₀) w := by
  obtain ⟨τ, ea, ea', h1, h2, h3⟩ := hw
  refine ⟨transport e.symm τ, ea, ea', h1, fun a => ?_, fun s => ?_⟩
  · rw [h2 a, transport_comap]
    congr 1
    generalize (Scheme.Modules.pullback g).mapIso e.symm = E
    apply Iso.ext
    change (τ.comap g a).inv ≫ (Scheme.Modules.pullback ((𝒰.comap g).U a).ι).map φ₀.hom ≫
        (Scheme.Modules.pullbackUnitIso ((𝒰.comap g).U a).ι).hom =
      ((τ.comap g a).inv ≫ ((Scheme.Modules.pullback ((𝒰.comap g).U a).ι).mapIso E).inv) ≫
        (Scheme.Modules.pullback ((𝒰.comap g).U a).ι).map (E.hom ≫ φ₀.hom) ≫
        (Scheme.Modules.pullbackUnitIso ((𝒰.comap g).U a).ι).hom
    simp
  · rw [transport_transition]
    exact h3 s
end S_AlgebraicGeometry_SmallExtension_isPicDeformationCocycle_of_iso
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.SmallExtension.isPicDeformationCocycle_of_iso
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X₀ Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X) [IsAffineHom i]
    (g : X₀ ⟶ X) [IsAffineHom g]
    (𝒰 : X.OrderedAffineCover)
    {M M' : X.Modules} (e : M ≅ M')
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.comap i) 1)
    (hw : SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M'
      ((Scheme.Modules.pullback g).mapIso e.symm ≪≫ φ₀) w := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmallExtension_isPicDeformationCocycle_of_iso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_preimage_preimage_of_isSeparated

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : X.OrderedAffineCover) (h₁ h₂ : X ⟶ X) [IsAffineHom h₁] [IsAffineHom h₂] :
    ∃ (𝒲 : X.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ h₁ ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧ (∀ w, 𝒲.U w ≤ h₂ ⁻¹ᵁ 𝒦.U (lam₂ w)) := by
  classical

  have hsep : IsSeparated (terminal.from X) := by
    rw [show terminal.from X = f ≫ terminal.from _ from terminal.hom_ext _ _]; infer_instance
  haveI : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance

  let e := (Fintype.equivFin (𝒦.ι × 𝒦.ι)).symm
  let 𝒲 : X.OrderedAffineCover :=
    { ι := Fin (Fintype.card (𝒦.ι × 𝒦.ι))
      U := fun j => h₁ ⁻¹ᵁ 𝒦.U (e j).1 ⊓ h₂ ⁻¹ᵁ 𝒦.U (e j).2
      isAffineOpen := fun j => ((𝒦.isAffineOpen _).preimage h₁).inf ((𝒦.isAffineOpen _).preimage h₂)
      iSup_eq_top := by
        have h1 : (⨆ a, h₁ ⁻¹ᵁ 𝒦.U a) = ⊤ := by rw [← Scheme.Hom.preimage_iSup, 𝒦.iSup_eq_top]; rfl
        have h2 : (⨆ b, h₂ ⁻¹ᵁ 𝒦.U b) = ⊤ := by rw [← Scheme.Hom.preimage_iSup, 𝒦.iSup_eq_top]; rfl
        have key : (⨆ p : 𝒦.ι × 𝒦.ι, h₁ ⁻¹ᵁ 𝒦.U p.1 ⊓ h₂ ⁻¹ᵁ 𝒦.U p.2) = ⊤ := by
          rw [iSup_prod]
          dsimp only
          rw [show (⨆ i, ⨆ j, h₁ ⁻¹ᵁ 𝒦.U i ⊓ h₂ ⁻¹ᵁ 𝒦.U j) = ⨆ i, (h₁ ⁻¹ᵁ 𝒦.U i ⊓ ⨆ j, h₂ ⁻¹ᵁ 𝒦.U j) from
              iSup_congr fun i => (inf_iSup_eq _ _).symm,
            ← iSup_inf_eq, h1, h2, top_inf_eq]
        rw [← key]
        exact e.iSup_comp (g := fun p : 𝒦.ι × 𝒦.ι => h₁ ⁻¹ᵁ 𝒦.U p.1 ⊓ h₂ ⁻¹ᵁ 𝒦.U p.2) }
  exact ⟨𝒲, fun j => (e j).1, fun j => (e j).2, fun j => inf_le_left, fun j => inf_le_right⟩
end S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_preimage_preimage_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.OrderedAffineCover.exists_refinement_preimage_preimage_of_isSeparated
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : X.OrderedAffineCover) (h₁ h₂ : X ⟶ X) [IsAffineHom h₁] [IsAffineHom h₂] :
    ∃ (𝒲 : X.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ h₁ ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧ (∀ w, 𝒲.U w ≤ h₂ ⁻¹ᵁ 𝒦.U (lam₂ w)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCover_exists_refinement_preimage_preimage_of_isSeparated.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec
attribute [-simp] ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.SmallExtension"

universe u v

noncomputable section

namespace SymmetricBundlePullbackTransport

theorem isPullback_of_lift {C : Type*} [Category C] {A A' B B' T T₁ : C} {f : A ⟶ B} {f' : A' ⟶ B'} {gA : A' ⟶ A}
    {b : B' ⟶ B} (hg : IsPullback gA f' f b) (ι'' : T ⟶ B') (ι₁ : T₁ ⟶ B) (j : T ⟶ T₁) (hbase : ι'' ≫ b = j ≫ ι₁)
    [HasPullback f' ι''] [HasPullback f ι₁]
    (u₁ : pullback f' ι'' ⟶ pullback f ι₁) (h1 : u₁ ≫ pullback.fst f ι₁ = pullback.fst f' ι'' ≫ gA)
    (h2 : u₁ ≫ pullback.snd f ι₁ = pullback.snd f' ι'' ≫ j) :
    IsPullback u₁ (pullback.snd f' ι'') (pullback.snd f ι₁) j := by
  have big := (IsPullback.of_hasPullback f' ι'').paste_horiz hg
  rw [← h1, hbase] at big
  exact IsPullback.of_right big h2 (IsPullback.of_hasPullback f ι₁)

variable {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}

theorem mul_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {t t' : T ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (P Q : SchemeHomOver t f) (P' Q' : SchemeHomOver t' f) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t P Q).1 = (L.mul t' P' Q').1 := by
  subst h
  obtain ⟨P, hP0⟩ := P; obtain ⟨Q, hQ0⟩ := Q; obtain ⟨P', hP1⟩ := P'; obtain ⟨Q', hQ1⟩ := Q'
  simp only at hP hQ
  subst hP; subst hQ
  rfl

theorem inv_val_congr (L : RelativeGroupLaw S f) {T : Scheme.{u}} {s s' : T ⟶ Spec (CommRingCat.of S)} (hs : s = s')
    (P : SchemeHomOver s f) (Q : SchemeHomOver s' f) (hPQ : P.1 = Q.1) : (L.inv s P).1 = (L.inv s' Q).1 := by
  subst hs; cases Subtype.ext hPQ; rfl

theorem locIsoOnBase_of_iso {R : Type u} [CommRing R] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R))
    {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (g ⁻¹ᵁ ⊤).ι).mapIso e⟩⟩

def transitionHom (G : RelativeGroupLaw S f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (t'' : T' ⟶ Spec (CommRingCat.of S)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t'') :
    letI := G.pointGroup t; letI := G.pointGroup t''; SchemeHomOver t f →* SchemeHomOver t'' f :=
  letI := G.pointGroup t; letI := G.pointGroup t''
  { toFun := GoodReductionJacobian.schemeHomOverComp ψ hψ
    map_one' := G.one_natural t t'' ψ hψ
    map_mul' := fun x y => G.mul_natural t t'' ψ hψ x y }

theorem inv_natural (G : RelativeGroupLaw S f) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S))
    (t'' : T' ⟶ Spec (CommRingCat.of S)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t'') (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) =
      G.inv t'' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := G.pointGroup t; letI := G.pointGroup t''
  exact map_inv (transitionHom G t t'' ψ hψ) x

variable {S' : Type u} [CommRing S'] {A' : Scheme.{u}} {f' : A' ⟶ Spec (CommRingCat.of S')}

def pushAlong (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
    {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') : SchemeHomOver (t' ≫ ψ) f :=
  ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩

@[scoped simp] theorem pushAlong_val (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A)
    (hu : u ≫ f = f' ≫ ψ) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') :
    (pushAlong ψ u hu t' P).1 = P.1 ≫ u := rfl

section Hom

variable (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
  (ψ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (u : A' ⟶ A) (hu : u ≫ f = f' ≫ ψ)
  (hom : ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
    (L'.mul t' P Q).1 ≫ u =
      (L.mul (t' ≫ ψ)
        ⟨P.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, P.2]⟩
        ⟨Q.1 ≫ u, by rw [Category.assoc, hu, ← Category.assoc, Q.2]⟩).1)

def pushHom {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    letI := L'.pointGroup t'
    letI := L.pointGroup (t' ≫ ψ)
    SchemeHomOver t' f' →* SchemeHomOver (t' ≫ ψ) f :=
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  MonoidHom.mk' (fun P => pushAlong ψ u hu t' P) (fun P Q => Subtype.ext (hom T t' P Q))

include hom in
theorem pushAlong_mul {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f') :
    pushAlong ψ u hu t' (L'.mul t' P Q) = L.mul (t' ≫ ψ) (pushAlong ψ u hu t' P) (pushAlong ψ u hu t' Q) :=
  Subtype.ext (hom T t' P Q)

include hom in
theorem pushAlong_one {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    pushAlong ψ u hu t' (L'.one t') = L.one (t' ≫ ψ) := by
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  exact map_one (pushHom L L' ψ u hu hom t')

include hom in
theorem pushAlong_inv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) (P : SchemeHomOver t' f') :
    pushAlong ψ u hu t' (L'.inv t' P) = L.inv (t' ≫ ψ) (pushAlong ψ u hu t' P) := by
  letI := L'.pointGroup t'
  letI := L.pointGroup (t' ≫ ψ)
  exact map_inv (pushHom L L' ψ u hu hom t') P

include hom in

theorem one_val_comp {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S')) :
    (L'.one t').1 ≫ u = (L.one (t' ≫ ψ)).1 :=
  congrArg Subtype.val (pushAlong_one L L' ψ u hu hom t')

include hom in

theorem negMor_comp : negMor f' L' ≫ u = u ≫ negMor f L := by
  have h1 : negMor f' L' ≫ u = (L.inv _ (pushAlong ψ u hu f' (idPt f'))).1 := by
    change (pushAlong ψ u hu f' (L'.inv f' (idPt f'))).1 = _
    rw [pushAlong_inv L L' ψ u hu hom]
  have h2 : u ≫ negMor f L = (L.inv (u ≫ f) (GoodReductionJacobian.schemeHomOverComp u rfl (idPt f))).1 := by
    change (GoodReductionJacobian.schemeHomOverComp u rfl (L.inv f (idPt f))).1 = _
    rw [inv_natural]
  rw [h1, h2]
  exact inv_val_congr L hu.symm _ _ (by simp [idPt])

include hom in

theorem addMor_comp :
    addMor f' L' ≫ u = pullback.map f' f' f f u u ψ hu.symm hu.symm ≫ addMor f L := by
  have lhs := hom _ (pullback.fst f' f' ≫ f') ⟨pullback.fst f' f', rfl⟩ ⟨pullback.snd f' f', pullback.condition.symm⟩
  have rhs := congrArg Subtype.val
    (L.mul_natural (pullback.fst f f ≫ f) (pullback.map f' f' f f u u ψ hu.symm hu.symm ≫ pullback.fst f f ≫ f)
      (pullback.map f' f' f f u u ψ hu.symm hu.symm) rfl ⟨pullback.fst f f, rfl⟩ ⟨pullback.snd f f, pullback.condition.symm⟩)
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at rhs
  rw [addMor, addMor, lhs, rhs]
  refine mul_val_congr L ?_ _ _ _ _ ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst_assoc, hu]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_fst]
  · simp only [GoodReductionJacobian.schemeHomOverComp_coe, pullback.lift_snd]

include hom in
theorem nonempty_mumfordBundleIso (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    Nonempty (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback (pullback.map f' f' f f u u ψ hu.symm hu.symm)).obj (mumfordBundle f L 𝓛)) := by
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm
  have hadd : addMor f' L' ≫ u = pp ≫ addMor f L := addMor_comp L L' ψ u hu hom
  have hfst : pullback.fst f' f' ≫ u = pp ≫ pullback.fst f f := by simp only [pp, pullback.lift_fst]
  have hsnd : pullback.snd f' f' ≫ u = pp ≫ pullback.snd f f := by simp only [pp, pullback.lift_snd]
  obtain ⟨D⟩ := hinv.pullback_dual_monoidalV2 u
  let J1 : (Scheme.Modules.pullback (addMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (addMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (addMor f' L') u).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hadd).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp pp (addMor f L)).app 𝓛).symm
  let J2 : (Scheme.Modules.pullback (pullback.fst f' f')).obj (Scheme.Modules.dual ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback (pullback.fst f' f')).mapIso D.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.fst f' f') u).app _ ≪≫ (Scheme.Modules.pullbackCongr hfst).app _ ≪≫
        ((Scheme.Modules.pullbackComp pp (pullback.fst f f)).app _).symm
  let J3 : (Scheme.Modules.pullback (pullback.snd f' f')).obj (Scheme.Modules.dual ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullback (pullback.snd f' f')).mapIso D.symm ≪≫
      (Scheme.Modules.pullbackComp (pullback.snd f' f') u).app _ ≪≫ (Scheme.Modules.pullbackCongr hsnd).app _ ≪≫
        ((Scheme.Modules.pullbackComp pp (pullback.snd f f)).app _).symm
  exact ⟨(J1 ⊗ᵢ (J2 ⊗ᵢ J3)) ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso pp _ _).symm ≪≫
      (Scheme.Modules.pullbackTensorObjIso pp _ _).symm⟩

include hom in

theorem locIso_sliceAt_iff (hP : IsPullback u f' f ψ) (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)
    {R : Type u} [CommRing R] (t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S')) (x' : SchemeHomOver t' f') :
    LocIsoOnBase (pullback.snd f' t')
        ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)))
        (𝟙_ ((pullback f' t').Modules)) ↔
      LocIsoOnBase (pullback.snd f (t' ≫ ψ))
        ((Scheme.Modules.pullback (sliceAt f (pushAlong ψ u hu t' x'))).obj (mumfordBundle f L 𝓛))
        (𝟙_ ((pullback f (t' ≫ ψ)).Modules)) := by
  obtain ⟨ΛIso⟩ := nonempty_mumfordBundleIso L L' ψ u hu hom 𝓛 hinv
  let x : SchemeHomOver (t' ≫ ψ) f := pushAlong ψ u hu t' x'
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm

  let r : pullback f (t' ≫ ψ) ⟶ pullback f' t' :=
    pullback.lift
      (hP.lift (pullback.fst f (t' ≫ ψ)) (pullback.snd f (t' ≫ ψ) ≫ t')
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.snd f (t' ≫ ψ)) (by rw [IsPullback.lift_snd])
  let s : pullback f' t' ⟶ pullback f (t' ≫ ψ) :=
    pullback.lift (pullback.fst f' t' ≫ u) (pullback.snd f' t')
      (by rw [Category.assoc, hu, ← Category.assoc, pullback.condition, Category.assoc])
  have hr : r ≫ pullback.snd f' t' = pullback.snd f (t' ≫ ψ) ≫ 𝟙 _ := by
    simp only [r, pullback.lift_snd, Category.comp_id]
  have hs : s ≫ pullback.snd f (t' ≫ ψ) = pullback.snd f' t' ≫ 𝟙 _ := by
    simp only [s, pullback.lift_snd, Category.comp_id]
  have hslice_r : (r ≫ sliceAt f' x') ≫ pp = sliceAt f x := by
    apply pullback.hom_ext
    · simp only [r, pp, sliceAt, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.lift_fst]
    · simp only [r, pp, sliceAt, x, pushAlong, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  have hslice_s : s ≫ sliceAt f x = sliceAt f' x' ≫ pp := by
    apply pullback.hom_ext
    · simp only [s, pp, sliceAt, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [s, pp, sliceAt, x, pushAlong, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

  let I1r : (Scheme.Modules.pullback r).obj (𝟙_ (pullback f' t').Modules) ≅ 𝟙_ _ :=
    Scheme.Modules.pullbackTensorUnitObjIso r
  let I2r : (Scheme.Modules.pullback r).obj
        ((Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛))) ≅
      (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛) :=
    (Scheme.Modules.pullback r).mapIso ((Scheme.Modules.pullback (sliceAt f' x')).mapIso ΛIso) ≪≫
      (Scheme.Modules.pullbackComp r (sliceAt f' x')).app _ ≪≫
        (Scheme.Modules.pullbackComp (r ≫ sliceAt f' x') pp).app _ ≪≫
          (Scheme.Modules.pullbackCongr hslice_r).app _

  let I1s : (Scheme.Modules.pullback s).obj (𝟙_ (pullback f (t' ≫ ψ)).Modules) ≅ 𝟙_ _ :=
    Scheme.Modules.pullbackTensorUnitObjIso s
  let I2s : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) ≅
      (Scheme.Modules.pullback (sliceAt f' x')).obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) :=
    (Scheme.Modules.pullbackComp s (sliceAt f x)).app _ ≪≫
      (Scheme.Modules.pullbackCongr hslice_s).app _ ≪≫
        ((Scheme.Modules.pullbackComp (sliceAt f' x') pp).app _).symm ≪≫
          (Scheme.Modules.pullback (sliceAt f' x')).mapIso ΛIso.symm
  constructor
  · intro H'
    have Hr := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
      (g := pullback.snd f' t') (pullback.snd f (t' ≫ ψ)) r (𝟙 _) hr H'
    exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ I2r.symm)
      ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans Hr (locIsoOnBase_of_iso _ I1r))
  · intro H
    have Hs := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
      (g := pullback.snd f (t' ≫ ψ)) (pullback.snd f' t') s (𝟙 _) hs H
    exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ I2s.symm)
      ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans Hs (locIsoOnBase_of_iso _ I1s))

include hom in

theorem mul_self_eq_one_iff (hP : IsPullback u f' f ψ) {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S'))
    (x' : SchemeHomOver t' f') :
    L'.mul t' x' x' = L'.one t' ↔
      L.mul (t' ≫ ψ) (pushAlong ψ u hu t' x') (pushAlong ψ u hu t' x') = L.one (t' ≫ ψ) := by
  constructor
  · intro h
    rw [← pushAlong_mul L L' ψ u hu hom, h, pushAlong_one L L' ψ u hu hom]
  · intro h
    apply Subtype.ext
    apply hP.hom_ext
    · rw [one_val_comp L L' ψ u hu hom t']
      exact (hom T t' x' x').trans (congrArg Subtype.val h)
    · rw [(L'.mul t' x' x').2, (L'.one t').2]

include hom in

theorem kernelTrivial_of_isPullback (hP : IsPullback u f' f ψ)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hker : KernelTrivial f L 𝓛) :
    KernelTrivial f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  intro R _ t' x' H'
  have hx : pushAlong ψ u hu t' x' = L.one (t' ≫ ψ) :=
    hker R (t' ≫ ψ) (pushAlong ψ u hu t' x') ((locIso_sliceAt_iff L L' ψ u hu hom hP 𝓛 hinv t' x').1 H')
  apply Subtype.ext
  apply hP.hom_ext
  · rw [one_val_comp L L' ψ u hu hom t']
    exact congrArg Subtype.val hx
  · rw [x'.2, (L'.one t').2]

include hom in

theorem kernelIsTwoTorsion_of_isPullback (hP : IsPullback u f' f ψ)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hK : KernelIsTwoTorsion f L 𝓛) :
    KernelIsTwoTorsion f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  intro R _ t' x'
  rw [locIso_sliceAt_iff L L' ψ u hu hom hP 𝓛 hinv t' x', hK R (t' ≫ ψ) (pushAlong ψ u hu t' x'),
    mul_self_eq_one_iff L L' ψ u hu hom hP t' x']

include hom in
theorem rosatiCompatible_of_comm {I : Type v} (act : I → (A ⟶ A)) (act_over : ∀ b : I, act b ≫ f = f)
    (act' : I → (A' ⟶ A')) (act'_over : ∀ b : I, act' b ≫ f' = f') (hact : ∀ b : I, act' b ≫ u = u ≫ act b)
    (star : I → I) (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)
    (hros : RosatiCompatible f L 𝓛 act act_over star) :
    RosatiCompatible f' L' ((Scheme.Modules.pullback u).obj 𝓛) act' act'_over star := by
  obtain ⟨ΛIso⟩ := nonempty_mumfordBundleIso L L' ψ u hu hom 𝓛 hinv
  intro b
  let pp : pullback f' f' ⟶ pullback f f := pullback.map f' f' f f u u ψ hu.symm hu.symm
  have comm : pp ≫ (pullback.fst f f ≫ f) = (pullback.fst f' f' ≫ f') ≫ ψ := by
    simp only [pp, Category.assoc, pullback.lift_fst_assoc, hu]
  have H := AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
    (g := pullback.fst f f ≫ f) (pullback.fst f' f' ≫ f') pp ψ comm (hros b)

  let m : pullback f f ⟶ pullback f f :=
    pullback.lift (pullback.fst f f) (pullback.snd f f ≫ act b) (by rw [Category.assoc, act_over]; exact pullback.condition)
  let m' : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f') (pullback.snd f' f' ≫ act' b)
      (by rw [Category.assoc, act'_over]; exact pullback.condition)
  let n : pullback f f ⟶ pullback f f :=
    pullback.lift (pullback.fst f f ≫ act (star b)) (pullback.snd f f)
      (by rw [Category.assoc, act_over]; exact pullback.condition)
  let n' : pullback f' f' ⟶ pullback f' f' :=
    pullback.lift (pullback.fst f' f' ≫ act' (star b)) (pullback.snd f' f')
      (by rw [Category.assoc, act'_over]; exact pullback.condition)
  have hm : m' ≫ pp = pp ≫ m := by
    apply pullback.hom_ext
    · simp only [m, m', pp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [m, m', pp, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hact]
  have hn : n' ≫ pp = pp ≫ n := by
    apply pullback.hom_ext
    · simp only [n, n', pp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hact]
    · simp only [n, n', pp, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  let Im : (Scheme.Modules.pullback m').obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback m).obj (mumfordBundle f L 𝓛)) :=
    (Scheme.Modules.pullback m').mapIso ΛIso ≪≫ (Scheme.Modules.pullbackComp m' pp).app _ ≪≫
      (Scheme.Modules.pullbackCongr hm).app _ ≪≫ ((Scheme.Modules.pullbackComp pp m).app _).symm
  let In : (Scheme.Modules.pullback n').obj (mumfordBundle f' L' ((Scheme.Modules.pullback u).obj 𝓛)) ≅
      (Scheme.Modules.pullback pp).obj ((Scheme.Modules.pullback n).obj (mumfordBundle f L 𝓛)) :=
    (Scheme.Modules.pullback n').mapIso ΛIso ≪≫ (Scheme.Modules.pullbackComp n' pp).app _ ≪≫
      (Scheme.Modules.pullbackCongr hn).app _ ≪≫ ((Scheme.Modules.pullbackComp pp n).app _).symm
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans (locIsoOnBase_of_iso _ Im)
    ((AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence _).trans H (locIsoOnBase_of_iso _ In.symm))

include hom in

theorem isSymmetric_of_comm (𝓛 : A.Modules) (hs : IsSymmetric f L 𝓛) :
    IsSymmetric f' L' ((Scheme.Modules.pullback u).obj 𝓛) := by
  have h1 : LocIsoOnBase f' ((Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛))
      ((Scheme.Modules.pullback u).obj 𝓛) :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq (g := f) f' u ψ hu hs
  have e : (Scheme.Modules.pullback (negMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛) ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback (negMor f L)).obj 𝓛) :=
    (Scheme.Modules.pullbackComp (negMor f' L') u).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (negMor_comp L L' ψ u hu hom)).app 𝓛 ≪≫
      ((Scheme.Modules.pullbackComp u (negMor f L)).app 𝓛).symm
  exact (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f').trans (locIsoOnBase_of_iso f' e) h1

include hom in

theorem root_transport (hP : IsPullback u f' f ψ) (M 𝓛₀ : A.Modules) (h0inv : Scheme.Modules.IsInvertible 𝓛₀)
    (h0ker : KernelTrivial f L 𝓛₀)
    (h0loc : LocIsoOnBase f M (𝓛₀ ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛₀)) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback u).obj 𝓛₀) ∧
      KernelTrivial f' L' ((Scheme.Modules.pullback u).obj 𝓛₀) ∧
      LocIsoOnBase f' ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj 𝓛₀ ⊗
          (Scheme.Modules.pullback (negMor f' L')).obj ((Scheme.Modules.pullback u).obj 𝓛₀)) := by
  refine ⟨h0inv.pullback u, kernelTrivial_of_isPullback L L' ψ u hu hom hP 𝓛₀ h0inv h0ker, ?_⟩
  have H : LocIsoOnBase f' ((Scheme.Modules.pullback u).obj M)
      ((Scheme.Modules.pullback u).obj (𝓛₀ ⊗ (Scheme.Modules.pullback (negMor f L)).obj 𝓛₀)) :=
    AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq (g := f) f' u ψ hu h0loc
  refine (AlgebraicGeometry.Polarisation.LocIsoOnBase.equivalence f').trans H (locIsoOnBase_of_iso f' ?_)
  exact Scheme.Modules.pullbackTensorObjIso u _ _ ≪≫
    whiskerLeftIso _
      ((Scheme.Modules.pullbackComp u (negMor f L)).app 𝓛₀ ≪≫
        (Scheme.Modules.pullbackCongr (negMor_comp L L' ψ u hu hom).symm).app 𝓛₀ ≪≫
        ((Scheme.Modules.pullbackComp (negMor f' L') u).app 𝓛₀).symm)

end Hom

end SymmetricBundlePullbackTransport
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing.SymmetricBundlePullbackTransport"

namespace DualModuleIso

noncomputable def dualIso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') :
    Scheme.Modules.dual M ≅ Scheme.Modules.dual M' :=
  ((MonoidalClosed.internalHom.mapIso e.op).app (𝟙_ X.Modules)).symm
end DualModuleIso
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing.SymmetricBundlePullbackTransport"

theorem solution
    {B₁ B₀ : Type} [CommRing B₁] [IsLocalRing B₁] [IsNoetherianRing B₁] [CommRing B₀] [Algebra B₁ B₀]
    (hπ : Function.Surjective (algebraMap B₁ B₀))
    (hK : RingHom.ker (algebraMap B₁ B₀) * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    (hKm : IsLocalRing.maximalIdeal B₁ * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B₁)}
    (L : RelativeGroupLaw B₁ f) (hA : AbelianSchemePropertyBundle B₁ f)
    {A₀ : Scheme.{0}} {f₀ : A₀ ⟶ Spec (CommRingCat.of B₀)} (L₀ : RelativeGroupLaw B₀ f₀)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom (algebraMap B₁ B₀))))
    (hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of B₀)) (P Q : SchemeHomOver t' f₀),
      (L₀.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap B₁ B₀)))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (M M' : (pullback f f).Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')

    (h0 : Nonempty
      ((Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj M ≅
        (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj M'))

    (h1 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj M ≅ 𝟙_ _))
    (h2 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M) ≅ 𝟙_ _))
    (h1' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj M' ≅ 𝟙_ _))
    (h2' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M') ≅ 𝟙_ _)) :
    Nonempty (M ≅ M') := by
  classical

  let π : B₁ →+* B₀ := algebraMap B₁ B₀
  let X := pullback f f
  let F : X ⟶ Spec (CommRingCat.of B₁) := pullback.fst f f ≫ f
  let X₀ := pullback f₀ f₀
  let F₀ : X₀ ⟶ Spec (CommRingCat.of B₀) := pullback.fst f₀ f₀ ≫ f₀
  let gg : X₀ ⟶ X := pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
    (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc])
  let rk := Spec.map (CommRingCat.ofHom (IsLocalRing.residue B₁))
  let Ak := pullback f rk
  let gk : Ak ⟶ A := pullback.fst f rk
  let fk : Ak ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField B₁)) := pullback.snd f rk
  have hAk_sq : IsPullback gk fk f rk := IsPullback.of_hasPullback _ _
  let Xk := pullback fk fk
  let Fk : Xk ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField B₁)) := pullback.fst fk fk ≫ fk
  let ii : Xk ⟶ X := pullback.lift (pullback.fst fk fk ≫ gk) (pullback.snd fk fk ≫ gk)
    (by rw [Category.assoc, Category.assoc, hAk_sq.w, ← Category.assoc, pullback.condition, Category.assoc])

  haveI : IsProper f := hA.proper
  haveI : Smooth f := hA.smooth
  haveI : IsSeparated f := inferInstance
  haveI : Flat f := inferInstance
  haveI : IsSeparated F := inferInstance
  haveI : Flat F := inferInstance
  haveI : CompactSpace ↥A := QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)

  have prodCart : ∀ {S' : Scheme.{0}} {A' : Scheme.{0}} (f' : A' ⟶ S') (u : A' ⟶ A) (s : S' ⟶ Spec (CommRingCat.of B₁))
      (hu : IsPullback u f' f s) (uu : pullback f' f' ⟶ X) (h1 : uu ≫ pullback.fst f f = pullback.fst f' f' ≫ u)
      (h2 : uu ≫ pullback.snd f f = pullback.snd f' f' ≫ u),
      IsPullback uu (pullback.fst f' f' ≫ f') F s := by
    intro S' A' f' u s hu uu h1 h2
    have sq₀ : IsPullback (pullback.snd f' f') (pullback.fst f' f') f' f' := (IsPullback.of_hasPullback _ _).flip
    have sqX : IsPullback (pullback.snd f f) (pullback.fst f f) f f := (IsPullback.of_hasPullback _ _).flip
    have O : IsPullback (uu ≫ pullback.snd f f) (pullback.fst f' f') f (u ≫ f) := by
      rw [h2, hu.w]; exact sq₀.paste_horiz hu
    have hq : IsPullback uu (pullback.fst f' f') (pullback.fst f f) u := IsPullback.of_right O h1 sqX
    exact hq.paste_vert hu
  have hgg : IsPullback gg F₀ F (Spec.map (CommRingCat.ofHom π)) :=
    prodCart f₀ g _ hg gg (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hii : IsPullback ii Fk F rk :=
    prodCart fk gk rk hAk_sq ii (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom π)) := IsClosedImmersion.spec_of_surjective _ hπ
  haveI : IsClosedImmersion gg := MorphismProperty.of_isPullback hgg.flip inferInstance
  haveI : IsClosedImmersion rk := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsClosedImmersion ii := MorphismProperty.of_isPullback hii.flip inferInstance
  haveI : IsClosedImmersion gk := MorphismProperty.of_isPullback hAk_sq.flip inferInstance
  haveI : IsClosedImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  have hAk : AbelianSchemePropertyBundle (IsLocalRing.ResidueField B₁) fk := hA.of_isPullback hAk_sq

  have hker_top : RingHom.ker π ≠ ⊤ := by
    intro h
    have h1 : (1 : B₁) ∈ RingHom.ker π * RingHom.ker π := by
      simpa only [h, Ideal.top_mul] using (Submodule.mem_top : (1 : B₁) ∈ (⊤ : Ideal B₁))
    rw [hK] at h1
    exact one_ne_zero ((Submodule.mem_bot B₁).mp h1)
  have hI : RingHom.ker π ≤ IsLocalRing.maximalIdeal B₁ := IsLocalRing.le_maximalIdeal hker_top
  have hsmall' : RingHom.ker π * IsLocalRing.maximalIdeal B₁ = ⊥ := by rw [mul_comm]; exact hKm
  let V : Submodule B₁ B₁ := RingHom.ker π
  have hVtors : Module.IsTorsionBySet B₁ ↥V (IsLocalRing.maximalIdeal B₁ : Set B₁) := by
    rintro v ⟨m, hm⟩
    refine Subtype.ext ?_
    have : m * (v : B₁) ∈ IsLocalRing.maximalIdeal B₁ * RingHom.ker π := Ideal.mul_mem_mul hm v.2
    rw [hKm] at this
    simpa [smul_eq_mul, mul_comm] using (Submodule.mem_bot B₁).mp this
  letI modV : Module (IsLocalRing.ResidueField B₁) ↥V := hVtors.module
  haveI : IsScalarTower B₁ (IsLocalRing.ResidueField B₁) ↥V := hVtors.isScalarTower
  haveI : Module.Finite B₁ ↥V := inferInstance
  haveI : Module.Finite (IsLocalRing.ResidueField B₁) ↥V :=
    Module.Finite.of_restrictScalars_finite B₁ (IsLocalRing.ResidueField B₁) ↥V
  have hιI : LinearMap.range V.subtype = Submodule.restrictScalars B₁ (RingHom.ker π) := by
    rw [Submodule.range_subtype, Submodule.restrictScalars_self]
  have hJ : ∀ v w : ↥V, V.subtype v * V.subtype w = 0 := by
    intro v w
    have : (v : B₁) * (w : B₁) ∈ RingHom.ker π * RingHom.ker π := Ideal.mul_mem_mul v.2 w.2
    rw [hK] at this
    exact (Submodule.mem_bot B₁).mp this

  let N : X.Modules := M ⊗ Scheme.Modules.dual M'
  have hN : Scheme.Modules.IsInvertible N :=
    hM.tensor_monoidalV2 (Scheme.Modules.IsInvertible.dual_monoidalV2 hM').1
  obtain ⟨e0⟩ := h0
  let φ₀ : (Scheme.Modules.pullback gg).obj N ≅ SheafOfModules.unit X₀.ringCatSheaf :=
    Scheme.Modules.pullbackTensorObjIso gg M (Scheme.Modules.dual M') ≪≫
      whiskerLeftIso _ ((Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 gg hM').some ≪≫
        (DualModuleIso.dualIso e0).symm) ≪≫
      (Scheme.Modules.IsInvertible.dual_monoidalV2 (hM.pullback gg)).2.some

  obtain ⟨𝒰₀, ⟨τ⟩⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible (𝟙 X) N hN
  obtain ⟨w, hw, hwcl⟩ :=
    AlgebraicGeometry.SmallExtension.exists_isPicDeformationCocycle_of_cechTrivialisation
      π hπ hsmall' hI ↥V V.subtype (Submodule.injective_subtype V) hιI
      F F₀ gg hgg Fk ii hii (𝒰₀.comap (𝟙 _)) N τ φ₀

  let e₁ : Spec (CommRingCat.of B₁) ⟶ A := (L.one (𝟙 _)).1
  have he₁ : e₁ ≫ f = 𝟙 _ := (L.one (𝟙 _)).2
  let e₀ : Spec (CommRingCat.of B₀) ⟶ A₀ := (L₀.one (𝟙 _)).1
  have he₀ : e₀ ≫ f₀ = 𝟙 _ := (L₀.one (𝟙 _)).2
  let Lk := L.baseChange rk
  let ek : Spec (CommRingCat.of (IsLocalRing.ResidueField B₁)) ⟶ Ak := (Lk.one (𝟙 _)).1
  have hek : ek ≫ fk = 𝟙 _ := (Lk.one (𝟙 _)).2

  have homk : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField B₁)))
      (P Q : SchemeHomOver t' fk),
      (Lk.mul t' P Q).1 ≫ gk =
        (L.mul (t' ≫ rk) ⟨P.1 ≫ gk, by rw [Category.assoc, hAk_sq.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ gk, by rw [Category.assoc, hAk_sq.w, ← Category.assoc, Q.2]⟩).1 :=
    fun T t' P Q => congrArg Subtype.val (RelativeGroupLaw.baseChangePointToBase_mul rk L t' P Q)
  have he₀g : e₀ ≫ g = Spec.map (CommRingCat.ofHom π) ≫ e₁ := by
    have h1 := SymmetricBundlePullbackTransport.one_val_comp L L₀ (Spec.map (CommRingCat.ofHom π)) g hg.w (fun T t' P Q => hg_mul t' P Q) (𝟙 _)
    have h2 := congrArg Subtype.val
      (L.one_natural (𝟙 _) ((𝟙 _) ≫ Spec.map (CommRingCat.ofHom π)) (Spec.map (CommRingCat.ofHom π)) (by simp))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    exact h1.trans h2.symm
  have hekg : ek ≫ gk = rk ≫ e₁ := by
    have h1 := SymmetricBundlePullbackTransport.one_val_comp L Lk rk gk hAk_sq.w homk (𝟙 _)
    have h2 := congrArg Subtype.val (L.one_natural (𝟙 _) ((𝟙 _) ≫ rk) rk (by simp))
    rw [GoodReductionJacobian.schemeHomOverComp_coe] at h2
    exact h1.trans h2.symm
  let s₁ : A ⟶ X := pullback.lift (𝟙 A) (f ≫ e₁) (by simp [he₁])
  let s₂ : A ⟶ X := pullback.lift (f ≫ e₁) (𝟙 A) (by simp [he₁])
  let s0₁ : A₀ ⟶ X₀ := pullback.lift (𝟙 A₀) (f₀ ≫ e₀) (by simp [he₀])
  let s0₂ : A₀ ⟶ X₀ := pullback.lift (f₀ ≫ e₀) (𝟙 A₀) (by simp [he₀])
  let sk₁ : Ak ⟶ Xk := pullback.lift (𝟙 Ak) (fk ≫ ek) (by simp [hek])
  let sk₂ : Ak ⟶ Xk := pullback.lift (fk ≫ ek) (𝟙 Ak) (by simp [hek])
  have s₁f : s₁ ≫ pullback.fst f f = 𝟙 A := pullback.lift_fst _ _ _
  have s₁s : s₁ ≫ pullback.snd f f = f ≫ e₁ := pullback.lift_snd _ _ _
  have s₂f : s₂ ≫ pullback.fst f f = f ≫ e₁ := pullback.lift_fst _ _ _
  have s₂s : s₂ ≫ pullback.snd f f = 𝟙 A := pullback.lift_snd _ _ _
  have s0₁f : s0₁ ≫ pullback.fst f₀ f₀ = 𝟙 A₀ := pullback.lift_fst _ _ _
  have s0₁s : s0₁ ≫ pullback.snd f₀ f₀ = f₀ ≫ e₀ := pullback.lift_snd _ _ _
  have s0₂f : s0₂ ≫ pullback.fst f₀ f₀ = f₀ ≫ e₀ := pullback.lift_fst _ _ _
  have s0₂s : s0₂ ≫ pullback.snd f₀ f₀ = 𝟙 A₀ := pullback.lift_snd _ _ _
  have sk₁f : sk₁ ≫ pullback.fst fk fk = 𝟙 Ak := pullback.lift_fst _ _ _
  have sk₁s : sk₁ ≫ pullback.snd fk fk = fk ≫ ek := pullback.lift_snd _ _ _
  have sk₂f : sk₂ ≫ pullback.fst fk fk = fk ≫ ek := pullback.lift_fst _ _ _
  have sk₂s : sk₂ ≫ pullback.snd fk fk = 𝟙 Ak := pullback.lift_snd _ _ _
  have ggf : gg ≫ pullback.fst f f = pullback.fst f₀ f₀ ≫ g := pullback.lift_fst _ _ _
  have ggs : gg ≫ pullback.snd f f = pullback.snd f₀ f₀ ≫ g := pullback.lift_snd _ _ _
  have iif : ii ≫ pullback.fst f f = pullback.fst fk fk ≫ gk := pullback.lift_fst _ _ _
  have iis : ii ≫ pullback.snd f f = pullback.snd fk fk ≫ gk := pullback.lift_snd _ _ _
  have hs₁F : s₁ ≫ F = f := by
    show s₁ ≫ pullback.fst f f ≫ f = f
    rw [← Category.assoc, s₁f, Category.id_comp]
  have hs₂F : s₂ ≫ F = f := by
    show s₂ ≫ pullback.fst f f ≫ f = f
    rw [← Category.assoc, s₂f, Category.assoc, he₁, Category.comp_id]
  have hs0₁ : s0₁ ≫ gg = g ≫ s₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, ggf, ← Category.assoc, s0₁f, Category.id_comp, Category.assoc, s₁f, Category.comp_id]
    · rw [Category.assoc, ggs, ← Category.assoc, s0₁s, Category.assoc, he₀g, ← Category.assoc, ← hg.w]
      simp only [Category.assoc, s₁s]
  have hs0₂ : s0₂ ≫ gg = g ≫ s₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, ggf, ← Category.assoc, s0₂f, Category.assoc, he₀g, ← Category.assoc, ← hg.w]
      simp only [Category.assoc, s₂f]
    · rw [Category.assoc, ggs, ← Category.assoc, s0₂s, Category.id_comp, Category.assoc, s₂s, Category.comp_id]
  have hsk₁ : sk₁ ≫ ii = gk ≫ s₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, iif, ← Category.assoc, sk₁f, Category.id_comp, Category.assoc, s₁f, Category.comp_id]
    · rw [Category.assoc, iis, ← Category.assoc, sk₁s, Category.assoc, hekg, ← Category.assoc, ← hAk_sq.w]
      simp only [Category.assoc, s₁s]
  have hsk₂ : sk₂ ≫ ii = gk ≫ s₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, iif, ← Category.assoc, sk₂f, Category.assoc, hekg, ← Category.assoc, ← hAk_sq.w]
      simp only [Category.assoc, s₂f]
    · rw [Category.assoc, iis, ← Category.assoc, sk₂s, Category.id_comp, Category.assoc, s₂s, Category.comp_id]
  have hsk₁F : sk₁ ≫ Fk = fk := by
    show sk₁ ≫ pullback.fst fk fk ≫ fk = fk
    rw [← Category.assoc, sk₁f, Category.id_comp]
  have hsk₂F : sk₂ ≫ Fk = fk := by
    show sk₂ ≫ pullback.fst fk fk ≫ fk = fk
    rw [← Category.assoc, sk₂f, Category.assoc, hek, Category.comp_id]

  obtain ⟨𝒱, lam, hlam⟩ := AlgebraicGeometry.Scheme.OrderedAffineCover.exists_forall_le_preimage_of_compactSpace
    (fun _ : Fin 2 => X) (fun j => if j = 0 then s₁ else s₂) (fun _ => 𝒰₀.comap (𝟙 _))
  have hlam₁ : ∀ v, 𝒱.U v ≤ s₁ ⁻¹ᵁ (𝒰₀.comap (𝟙 _)).U (lam 0 v) := fun v => by simpa using hlam 0 v
  have hlam₂ : ∀ v, 𝒱.U v ≤ s₂ ⁻¹ᵁ (𝒰₀.comap (𝟙 _)).U (lam 1 v) := fun v => by simpa using hlam 1 v
  have hlamk₁ : ∀ v, (𝒱.comap gk).U v ≤ sk₁ ⁻¹ᵁ ((𝒰₀.comap (𝟙 _)).comap ii).U (lam 0 v) := by
    intro v
    show gk ⁻¹ᵁ 𝒱.U v ≤ sk₁ ⁻¹ᵁ (ii ⁻¹ᵁ ((𝒰₀.comap (𝟙 _)).U (lam 0 v)))
    rw [← Scheme.Hom.comp_preimage, hsk₁, Scheme.Hom.comp_preimage]
    exact fun p hp => hlam₁ v hp
  have hlamk₂ : ∀ v, (𝒱.comap gk).U v ≤ sk₂ ⁻¹ᵁ ((𝒰₀.comap (𝟙 _)).comap ii).U (lam 1 v) := by
    intro v
    show gk ⁻¹ᵁ 𝒱.U v ≤ sk₂ ⁻¹ᵁ (ii ⁻¹ᵁ ((𝒰₀.comap (𝟙 _)).U (lam 1 v)))
    rw [← Scheme.Hom.comp_preimage, hsk₂, Scheme.Hom.comp_preimage]
    exact fun p hp => hlam₂ v hp

  obtain ⟨w₁, hw₁eq, hw₁⟩ :=
    AlgebraicGeometry.SmallExtension.exists_isPicDeformationCocycle_pullback_eq_unitPullback ↥V V.subtype hJ
      F f gg g Fk fk ii gk s₁ hs₁F s0₁ hs0₁ sk₁ hsk₁ hsk₁F (𝒰₀.comap (𝟙 _)) 𝒱 (lam 0) hlam₁ hlamk₁ N φ₀ w hw
  obtain ⟨w₂, hw₂eq, hw₂⟩ :=
    AlgebraicGeometry.SmallExtension.exists_isPicDeformationCocycle_pullback_eq_unitPullback ↥V V.subtype hJ
      F f gg g Fk fk ii gk s₂ hs₂F s0₂ hs0₂ sk₂ hsk₂ hsk₂F (𝒰₀.comap (𝟙 _)) 𝒱 (lam 1) hlam₂ hlamk₂ N φ₀ w hw

  let φ := pullback.fst f (𝟙 (Spec (CommRingCat.of B₁)))
  have hφ : pullback.snd f (𝟙 (Spec (CommRingCat.of B₁))) = φ ≫ f := by
    have := pullback.condition (f := f) (g := 𝟙 (Spec (CommRingCat.of B₁)))
    rw [Category.comp_id] at this
    exact this.symm
  have hsl₁ : sliceAt f (L.one (𝟙 _)) = φ ≫ s₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, s₁f, Category.comp_id]; exact pullback.lift_fst _ _ _
    · rw [Category.assoc, s₁s, ← Category.assoc, ← hφ]; exact pullback.lift_snd _ _ _
  have hsl₂ : sliceAt f (L.one (𝟙 _)) ≫ (pullbackSymmetry f f).hom = φ ≫ s₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, Category.assoc, s₂f, ← Category.assoc, ← hφ]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, Category.assoc, s₂s, Category.comp_id]
      exact pullback.lift_fst _ _ _
  have bridge : ∀ (t : pullback f (𝟙 (Spec (CommRingCat.of B₁))) ⟶ X) (s : A ⟶ X) (hts : t = φ ≫ s) (P : X.Modules)
      (e : (Scheme.Modules.pullback t).obj P ≅ 𝟙_ _), Nonempty ((Scheme.Modules.pullback s).obj P ≅ 𝟙_ A.Modules) := by
    intro t s hts P e
    have e1 : (Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback s).obj P) ≅ 𝟙_ _ :=
      (Scheme.Modules.pullbackComp φ s).app P ≪≫ (Scheme.Modules.pullbackCongr hts.symm).app P ≪≫ e
    let back : ∀ Q : A.Modules, (Scheme.Modules.pullback (inv φ)).obj ((Scheme.Modules.pullback φ).obj Q) ≅ Q := fun Q =>
      (Scheme.Modules.pullbackComp (inv φ) φ).app Q ≪≫ (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id φ)).app Q ≪≫
        (Scheme.Modules.pullbackId A).app Q
    exact ⟨(back _).symm ≪≫ (Scheme.Modules.pullback (inv φ)).mapIso e1 ≪≫ Scheme.Modules.pullbackTensorUnitObjIso (inv φ)⟩
  have trivN : ∀ (s : A ⟶ X) (a : (Scheme.Modules.pullback s).obj M ≅ 𝟙_ _) (b : (Scheme.Modules.pullback s).obj M' ≅ 𝟙_ _),
      (Scheme.Modules.pullback s).obj N ≅ SheafOfModules.unit A.ringCatSheaf := fun s a b =>
    Scheme.Modules.pullbackTensorObjIso s M (Scheme.Modules.dual M') ≪≫
      (a ⊗ᵢ ((Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 s hM').some ≪≫ DualModuleIso.dualIso b)) ≪≫
      (Scheme.Modules.IsInvertible.dual_monoidalV2 (Scheme.Modules.isInvertible_unit A)).2.some
  obtain ⟨a₁⟩ := bridge _ s₁ hsl₁ M h1.some
  obtain ⟨b₁⟩ := bridge _ s₁ hsl₁ M' h1'.some
  obtain ⟨a₂⟩ := bridge _ s₂ hsl₂ M
    (((Scheme.Modules.pullbackComp (sliceAt f (L.one (𝟙 _))) (pullbackSymmetry f f).hom).app M).symm ≪≫ h2.some)
  obtain ⟨b₂⟩ := bridge _ s₂ hsl₂ M'
    (((Scheme.Modules.pullbackComp (sliceAt f (L.one (𝟙 _))) (pullbackSymmetry f f).hom).app M').symm ≪≫ h2'.some)
  have ε₁ : (Scheme.Modules.pullback s₁).obj N ≅ SheafOfModules.unit A.ringCatSheaf := trivN s₁ a₁ b₁
  have ε₂ : (Scheme.Modules.pullback s₂).obj N ≅ SheafOfModules.unit A.ringCatSheaf := trivN s₂ a₂ b₂

  have hH1 : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B₁)).inv ≫ f.appTop).hom := by
    have hsq : IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id B₁))) := by
      rw [CommRingCat.ofHom_id, Spec.map_id]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    exact hA.bijective_specIso_inv_comp_appTop_of_isPullback (RingHom.id B₁) f (𝟙 A) hsq
  have hH0 : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of B₀)).inv ≫ f₀.appTop).hom :=
    hA.bijective_specIso_inv_comp_appTop_of_isPullback π f₀ g hg
  obtain ⟨uas_trans, uas_refl⟩ := AlgebraicGeometry.Scheme.Modules.unitAutSection_trans_and_unitAutSection_refl (Y := A₀) ⊤

  have hcob : ∀ (s : A ⟶ X) (ε : (Scheme.Modules.pullback s).obj N ≅ SheafOfModules.unit A.ringCatSheaf)
      (φ' : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback s).obj N) ≅ SheafOfModules.unit A₀.ringCatSheaf)
      (w' : Module.Dual (IsLocalRing.ResidueField B₁) ↥V →ₗ[IsLocalRing.ResidueField B₁]
        (OModulePresheaf.unit fk).cochain (𝒱.comap gk) 1)
      (hw' : IsPicDeformationCocycle ↥V V.subtype f fk gk g 𝒱 ((Scheme.Modules.pullback s).obj N) φ' w'),
      ∀ ξ, w' ξ ∈ LinearMap.range ((OModulePresheaf.unit fk).d (𝒱.comap gk) 0) := by
    intro s ε φ' w' hw' ξ

    have h7 := AlgebraicGeometry.SmallExtension.isPicDeformationCocycle_of_iso ↥V V.subtype f fk gk g 𝒱 ε φ' w' hw'
    let ψ := (Scheme.Modules.pullback g).mapIso ε.symm ≪≫ φ'
    let φc := Scheme.Modules.pullbackUnitIso g
    let δ := (Scheme.Modules.pullbackUnitIso (⊤ : A₀.Opens).ι).symm ≪≫
      (Scheme.Modules.pullback (⊤ : A₀.Opens).ι).mapIso (ψ.symm ≪≫ φc) ≪≫ Scheme.Modules.pullbackUnitIso (⊤ : A₀.Opens).ι
    have hδu : IsUnit (Scheme.Modules.unitAutSection ⊤ δ) := by
      refine IsUnit.of_mul_eq_one (b := Scheme.Modules.unitAutSection ⊤ δ.symm) ?_
      rw [← uas_trans]
      convert uas_refl using 2
      exact Iso.self_symm_id δ
    obtain ⟨u, hu, hgu⟩ := AlgebraicGeometry.exists_isUnit_appTop_eq_of_bijective_of_surjective_of_ker_le_maximalIdeal
      π hπ hI f f₀ g hg.w hH1 hH0 _ hδu
    have h8 := AlgebraicGeometry.SmallExtension.isPicDeformationCocycle_of_appTop_eq_unitAutSection ↥V V.subtype f fk gk g 𝒱
      (SheafOfModules.unit A.ringCatSheaf) ψ φc u (↑hu.unit⁻¹ : Γ(A, ⊤)) hu.mul_val_inv hgu w' h7

    have h0' := AlgebraicGeometry.SmallExtension.isPicDeformationCocycle_unit_pullbackUnitIso_zero ↥V V.subtype f fk gk g 𝒱
    have hd := AlgebraicGeometry.SmallExtension.sub_mem_range_d_of_isPicDeformationCocycle_of_isPicDeformationCocycle
      π hπ hsmall' hI ↥V V.subtype (Submodule.injective_subtype V) hιI f f₀ g hg fk gk hAk_sq 𝒱 _ _ w' 0 h8 h0' ξ
    simpa using hd
  have hc₁ := hcob s₁ ε₁ _ w₁ hw₁
  have hc₂ := hcob s₂ ε₂ _ w₂ hw₂

  have hKun : ∀ ξ, w ξ ∈ LinearMap.range ((OModulePresheaf.unit Fk).d ((𝒰₀.comap (𝟙 _)).comap ii) 0) := by
    intro ξ
    refine GoodReductionJacobian.AbelianSchemePropertyBundle.mem_range_d_zero_of_unitPullback_section_mem_range
      (IsLocalRing.ResidueField B₁) fk hAk ek hek sk₁ sk₂ sk₁f sk₁s sk₂f sk₂s ((𝒰₀.comap (𝟙 _)).comap ii) (𝒱.comap gk) (𝒱.comap gk)
      (lam 0) (lam 1) hlamk₁ hlamk₂ (w ξ) (hwcl ξ) ?_ ?_
    · rw [← hw₁eq ξ]; exact hc₁ ξ
    · rw [← hw₂eq ξ]; exact hc₂ ξ

  obtain ⟨eN⟩ := AlgebraicGeometry.SmallExtension.nonempty_iso_unit_of_isPicDeformationCocycle_of_forall_mem_range
      π hπ hsmall' hI ↥V V.subtype (Submodule.injective_subtype V) hιI F F₀ gg hgg Fk ii hii (𝒰₀.comap (𝟙 _)) N φ₀ w hw hKun
  have eMM' : Scheme.Modules.dual M' ⊗ M' ≅ 𝟙_ X.Modules :=
    β_ _ _ ≪≫ (Scheme.Modules.IsInvertible.dual_monoidalV2 hM').2.some
  exact ⟨(ρ_ M).symm ≪≫ whiskerLeftIso M eMM'.symm ≪≫ (α_ M (Scheme.Modules.dual M') M').symm ≪≫
    whiskerRightIso eN M' ≪≫ λ_ M'⟩
end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe
attribute [-simp] NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
    {B₁ B₀ : Type} [CommRing B₁] [IsLocalRing B₁] [IsNoetherianRing B₁] [CommRing B₀] [Algebra B₁ B₀]
    (hπ : Function.Surjective (algebraMap B₁ B₀))
    (hK : RingHom.ker (algebraMap B₁ B₀) * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    (hKm : IsLocalRing.maximalIdeal B₁ * RingHom.ker (algebraMap B₁ B₀) = ⊥)
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B₁)}
    (L : RelativeGroupLaw B₁ f) (hA : AbelianSchemePropertyBundle B₁ f)
    {A₀ : Scheme.{0}} {f₀ : A₀ ⟶ Spec (CommRingCat.of B₀)} (L₀ : RelativeGroupLaw B₀ f₀)
    (g : A₀ ⟶ A) (hg : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom (algebraMap B₁ B₀))))
    (hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of B₀)) (P Q : SchemeHomOver t' f₀),
      (L₀.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap B₁ B₀)))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (M M' : (pullback f f).Modules) (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')

    (h0 : Nonempty
      ((Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj M ≅
        (Scheme.Modules.pullback
          (pullback.lift (pullback.fst f₀ f₀ ≫ g) (pullback.snd f₀ f₀ ≫ g)
            (by rw [Category.assoc, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc]))).obj M'))

    (h1 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj M ≅ 𝟙_ _))
    (h2 : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M) ≅ 𝟙_ _))
    (h1' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj M' ≅ 𝟙_ _))
    (h2' : Nonempty ((Scheme.Modules.pullback (sliceAt f (L.one (𝟙 (Spec (CommRingCat.of B₁)))))).obj
      ((Scheme.Modules.pullback (pullbackSymmetry f f).hom).obj M') ≅ 𝟙_ _)) :
    Nonempty (M ≅ M') := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing.solution
end
