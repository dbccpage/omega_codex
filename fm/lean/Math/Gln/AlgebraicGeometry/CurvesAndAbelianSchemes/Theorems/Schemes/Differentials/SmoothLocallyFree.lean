import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.RestrictOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.LocallyFreeOfRank
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.RankOneIffInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.BasisFromAffineOpens
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.FreeOfSectionBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.KaehlerLocalBasis
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme Scheme.Modules Scheme.Modules.exteriorPower"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Modules Opens PresheafOfModules Modules.exteriorPower"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "pullback presheaf presheafExteriorPower exteriorPower restrictPresheaf restrictPresheaf₀ restrictPresheafIsoRestrictPresheaf₀ sheafificationCompPullbackIso restrictOpen restrictOpenIsoPullback"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

noncomputable def restrictPresheaf₀CompPresheafExteriorPowerIso (n : ℕ) (U : X.Opens) :
    presheafExteriorPower X n ⋙ restrictPresheaf₀ U ≅
      restrictPresheaf₀ U ⋙ presheafExteriorPower (U : Scheme.{u}) n :=
  NatIso.ofComponents
    (fun P => PresheafOfModules.isoMk (fun V => Iso.refl _) (fun V W f => by
      simp only [Iso.refl_hom, Category.id_comp]
      rfl))
    (fun φ => by
      ext V : 1
      simp only [Functor.comp_map, PresheafOfModules.isoMk_hom_app,
        Iso.refl_hom, PresheafOfModules.comp_app, Category.comp_id, Category.id_comp]
      rfl)

noncomputable def restrictPresheafCompPresheafExteriorPowerIso (n : ℕ) (U : X.Opens) :
    presheafExteriorPower X n ⋙ restrictPresheaf U ≅
      restrictPresheaf U ⋙ presheafExteriorPower (U : Scheme.{u}) n :=
  Functor.isoWhiskerLeft _ (restrictPresheafIsoRestrictPresheaf₀ U) ≪≫
    restrictPresheaf₀CompPresheafExteriorPowerIso n U ≪≫
    Functor.isoWhiskerRight (restrictPresheafIsoRestrictPresheaf₀ U).symm _

section steps
variable (n : ℕ) (U : X.Opens) (M : X.Modules)

noncomputable def pullbackExteriorPowerIso_step1 :
    (Modules.pullback U.ι).obj ((exteriorPower X n).obj M) ≅
      (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((restrictPresheaf U).obj ((presheafExteriorPower X n).obj M.val)) :=
  (sheafificationCompPullbackIso U).app ((presheafExteriorPower X n).obj M.val)

noncomputable def pullbackExteriorPowerIso_step2 :
    (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((restrictPresheaf U).obj ((presheafExteriorPower X n).obj M.val)) ≅
      (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((presheafExteriorPower (U : Scheme.{u}) n).obj ((restrictPresheaf U).obj M.val)) :=
  (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).mapIso
    ((restrictPresheafCompPresheafExteriorPowerIso n U).app M.val)

noncomputable def pullbackExteriorPowerIso_step25 :
    (PresheafOfModules.sheafification (𝟙 (U : Scheme.{u}).ringCatSheaf.obj)).obj
        ((presheafExteriorPower (U : Scheme.{u}) n).obj ((restrictPresheaf U).obj M.val)) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((restrictOpen U).obj M) :=
  Iso.refl _

noncomputable def pullbackExteriorPowerIso_step3 :
    (exteriorPower (U : Scheme.{u}) n).obj ((restrictOpen U).obj M) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((Modules.pullback U.ι).obj M) :=
  (exteriorPower (U : Scheme.{u}) n).mapIso ((restrictOpenIsoPullback U).app M)

end steps

noncomputable def pullbackExteriorPowerIso (n : ℕ) (U : X.Opens) (M : X.Modules) :
    (Modules.pullback U.ι).obj ((exteriorPower X n).obj M) ≅
      (exteriorPower (U : Scheme.{u}) n).obj ((Modules.pullback U.ι).obj M) :=
  pullbackExteriorPowerIso_step1 n U M ≪≫ pullbackExteriorPowerIso_step2 n U M ≪≫
    pullbackExteriorPowerIso_step25 n U M ≪≫ pullbackExteriorPowerIso_step3 n U M

end AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback.AlgebraicGeometry in
theorem solution {X : Scheme.{u}} (n : ℕ) (U : X.Opens) (M : X.Modules) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.exteriorPower X n).obj M) ≅
      (Scheme.Modules.exteriorPower (U : Scheme.{u}) n).obj ((Scheme.Modules.pullback U.ι).obj M)) :=
  ⟨Scheme.Modules.pullbackExteriorPowerIso n U M⟩
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback
end FermatProofs
end
section
attribute [-simp] PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.nonempty_pullback_exteriorPower_iso_exteriorPower_pullback {X : Scheme.{u}} (n : ℕ) (U : X.Opens) (M : X.Modules) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.exteriorPower X n).obj M) ≅
      (Scheme.Modules.exteriorPower (U : Scheme.{u}) n).obj ((Scheme.Modules.pullback U.ι).obj M)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_exteriorPower_iso_exteriorPower_pullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits"

namespace exteriorPower
p2m_export "exteriorPower" "map ιMulti_family map_comp basis_apply ιMulti map_id"
p2m_open "exteriorPower"

variable (A : Type u) [CommRing A] (n : ℕ)

noncomputable scoped instance uniquePowersetCardFin : Unique (Set.powersetCard (Fin n) n) where
  default := Set.powersetCard.ofCard (n := n) (s := (Finset.univ : Finset (Fin n))) (by simp)
  uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
    rw [Fintype.card_fin]; exact Set.powersetCard.card_eq s))

noncomputable def topForm : ⋀[A]^n (Fin n → A) :=
  ιMulti_family A n (Pi.basisFun A (Fin n)) default

noncomputable abbrev topBasis : Module.Basis (Set.powersetCard (Fin n) n) A (⋀[A]^n (Fin n → A)) :=
  (Pi.basisFun A (Fin n)).exteriorPower n

lemma topBasis_apply (s : Set.powersetCard (Fin n) n) : topBasis A n s = topForm A n := by
  rw [Subsingleton.elim s default, basis_apply]
  rfl

noncomputable def topEquiv : ⋀[A]^n (Fin n → A) ≃ₗ[A] A :=
  (topBasis A n).repr ≪≫ₗ Finsupp.LinearEquiv.finsuppUnique A A _

@[scoped simp] lemma topEquiv_topForm : topEquiv A n (topForm A n) = 1 := by
  have h := (topBasis A n).repr_self default
  rw [topBasis_apply] at h
  rw [topEquiv, LinearEquiv.trans_apply, h, Finsupp.LinearEquiv.finsuppUnique_apply,
    Finsupp.single_eq_same]

lemma topEquiv_symm_apply (a : A) : (topEquiv A n).symm a = a • topForm A n := by
  apply (topEquiv A n).injective
  rw [LinearEquiv.apply_symm_apply, map_smul (topEquiv A n) a (topForm A n), topEquiv_topForm,
    smul_eq_mul, mul_one]

lemma eq_topEquiv_smul_topForm (x : ⋀[A]^n (Fin n → A)) : x = topEquiv A n x • topForm A n := by
  conv_lhs => rw [← (topEquiv A n).symm_apply_apply x]
  rw [topEquiv_symm_apply]

lemma exists_eq_smul_topForm (x : ⋀[A]^n (Fin n → A)) : ∃ a : A, x = a • topForm A n :=
  ⟨_, eq_topEquiv_smul_topForm A n x⟩

end exteriorPower
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower"

namespace PresheafOfModules
p2m_export "PresheafOfModules" "sheafification presheaf sections map_id sheafificationAdjunction evaluation map ofPresheaf hom_ext evaluationJointlyReflectsLimits unit free restriction map_comp isSheaf_of_isLimit homMk obj ExteriorPower.mapₗ ExteriorPower.mapₗ_ιMulti ExteriorPower.mapₗ_smul ExteriorPower.presheafAb exteriorPower"
p2m_open "PresheafOfModules"

variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u}) (n : ℕ)

noncomputable def piPowAb : Cᵒᵖ ⥤ Ab.{u} where
  obj X := AddCommGrpCat.of (Fin n → R.obj X)
  map {X Y} f := AddCommGrpCat.ofHom (AddMonoidHom.compLeft (R.map f).hom.toAddMonoidHom (Fin n))
  map_id X := by ext v i; simp
  map_comp f g := by ext v i; simp

noncomputable scoped instance instModulePiPowAb (X : Cᵒᵖ) :
    Module ((R ⋙ forget₂ CommRingCat RingCat).obj X) ((piPowAb R n).obj X) :=
  inferInstanceAs (Module (R.obj X) (Fin n → R.obj X))

noncomputable def piPow : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) :=
  @ofPresheaf C _ (R ⋙ forget₂ CommRingCat RingCat) (piPowAb R n) (fun X => instModulePiPowAb R n X)
    (fun X Y f r v => by
      funext i
      exact map_mul (R.map f).hom (show R.obj X from r) (v i))

lemma piPow_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (v : Fin n → R.obj X) (i : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from v) : Fin n → R.obj Y) i = R.map f (v i) := rfl

lemma piPow_map_basisFun {X Y : Cᵒᵖ} (f : X ⟶ Y) (j : Fin n) :
    ((piPow R n).map f (show (piPow R n).obj X from Pi.basisFun (R.obj X) (Fin n) j) :
      Fin n → R.obj Y) = Pi.basisFun (R.obj Y) (Fin n) j := by
  funext i
  rw [piPow_map_apply, Pi.basisFun_apply, Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

lemma mapₗ_topForm {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ExteriorPower.mapₗ n (piPow R n) f (exteriorPower.topForm (R.obj X) n) =
      exteriorPower.topForm (R.obj Y) n := by
  change ExteriorPower.mapₗ n (piPow R n) f (exteriorPower.ιMulti _ n _) = exteriorPower.ιMulti _ n _
  rw [ExteriorPower.mapₗ_ιMulti]
  congr 1
  funext i
  exact piPow_map_basisFun R n f _

lemma topEquiv_mapₗ {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ⋀[R.obj X]^n (Fin n → R.obj X)) :
    exteriorPower.topEquiv (R.obj Y) n (ExteriorPower.mapₗ n (piPow R n) f x) =
      R.map f (exteriorPower.topEquiv (R.obj X) n x) := by
  obtain ⟨a, rfl⟩ := exteriorPower.exists_eq_smul_topForm (R.obj X) n x
  rw [ExteriorPower.mapₗ_smul, mapₗ_topForm,
    map_smul (exteriorPower.topEquiv (R.obj Y) n) (R.map f a) (exteriorPower.topForm (R.obj Y) n),
    map_smul (exteriorPower.topEquiv (R.obj X) n) a (exteriorPower.topForm (R.obj X) n),
    exteriorPower.topEquiv_topForm, exteriorPower.topEquiv_topForm, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]

lemma unit_map_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (a : R.obj X) :
    ((unit (R ⋙ forget₂ CommRingCat RingCat)).map f
      (show (unit (R ⋙ forget₂ CommRingCat RingCat)).obj X from a) : R.obj Y) = R.map f a := rfl

noncomputable def piPowTopHomAb :
    ExteriorPower.presheafAb n (piPow R n) ⟶ (unit (R ⋙ forget₂ CommRingCat RingCat)).presheaf where
  app X := AddCommGrpCat.ofHom (X := ⋀[R.obj X]^n (Fin n → R.obj X)) (Y := R.obj X)
    (exteriorPower.topEquiv (R.obj X) n).toLinearMap.toAddMonoidHom
  naturality {X Y} f := by
    ext x
    exact topEquiv_mapₗ R n f x

noncomputable def piPowTopInvAb :
    (unit (R ⋙ forget₂ CommRingCat RingCat)).presheaf ⟶ ExteriorPower.presheafAb n (piPow R n) where
  app X := AddCommGrpCat.ofHom (X := R.obj X) (Y := ⋀[R.obj X]^n (Fin n → R.obj X))
    (LinearMap.toSpanSingleton (R.obj X) _ (exteriorPower.topForm (R.obj X) n)).toAddMonoidHom
  naturality {X Y} f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : R.obj X) => ?_)
    change (R.map f a) • exteriorPower.topForm (R.obj Y) n =
      ExteriorPower.mapₗ n (piPow R n) f (a • exteriorPower.topForm (R.obj X) n)
    rw [ExteriorPower.mapₗ_smul, mapₗ_topForm]

noncomputable def exteriorPowerPiPowIso :
    exteriorPower n (piPow R n) ≅ unit (R ⋙ forget₂ CommRingCat RingCat) where
  hom := homMk (piPowTopHomAb R n) (fun X r m =>
    map_smul (exteriorPower.topEquiv (R.obj X) n) (show R.obj X from r)
      (show ⋀[R.obj X]^n (Fin n → R.obj X) from m))
  inv := homMk (M₁ := unit _) (piPowTopInvAb R n) (fun X r a =>
    mul_smul (show R.obj X from r) (show R.obj X from a) (exteriorPower.topForm (R.obj X) n))
  hom_inv_id := by
    ext X : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (exteriorPower.eq_topEquiv_smul_topForm (R.obj X) n x).symm
  inv_hom_id := by
    ext X : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : R.obj X) => ?_)
    change exteriorPower.topEquiv (R.obj X) n (a • exteriorPower.topForm (R.obj X) n) = a
    rw [← exteriorPower.topEquiv_symm_apply, LinearEquiv.apply_symm_apply]

end PresheafOfModules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"

namespace PresheafOfModules
p2m_export "PresheafOfModules" "sheafification presheaf sections map_id sheafificationAdjunction evaluation map ofPresheaf hom_ext evaluationJointlyReflectsLimits unit free restriction map_comp isSheaf_of_isLimit homMk obj ExteriorPower.mapₗ ExteriorPower.mapₗ_ιMulti ExteriorPower.mapₗ_smul ExteriorPower.presheafAb exteriorPower"
p2m_open "PresheafOfModules"

lemma sum_app {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}} {M N : PresheafOfModules.{u} R}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (X : Cᵒᵖ) :
    (∑ i ∈ s, f i).app X = ∑ i ∈ s, (f i).app X :=
  Functor.map_sum (evaluation R X) f s

end PresheafOfModules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"

namespace SheafOfModules
p2m_export "SheafOfModules" "isColimitFreeCofan over forget val hom_ext evaluation isSheaf unit sections free"
p2m_open "SheafOfModules"

lemma sum_val {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  Functor.map_sum (SheafOfModules.forget R) f s

end SheafOfModules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme Scheme.Modules Scheme.Modules.exteriorPower"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "forget ringCatSheaf Modules Opens grothendieckTopology PresheafOfModules evaluation Modules.exteriorPower"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext presheaf isSheaf map_smul exteriorPower"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

open TopologicalSpace

variable (X : Scheme.{u}) (n : ℕ)

noncomputable abbrev piPowPresheaf : X.PresheafOfModules := PresheafOfModules.piPow X.sheaf.obj n

noncomputable abbrev ringCatSheafAb : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ RingCat.{u} AddCommGrpCat.{u})).obj X.ringCatSheaf

noncomputable def piPowCone :
    Cone (Discrete.functor (fun _ : Fin n => ringCatSheafAb X) ⋙ sheafToPresheaf _ _) where
  pt := (piPowPresheaf X n).presheaf
  π := Discrete.natTrans (fun i =>
    { app := fun V => AddCommGrpCat.ofHom (X := Fin n → (X.presheaf.obj V : Type u))
        (Y := (X.presheaf.obj V : Type u))
        (Pi.evalAddMonoidHom (fun _ : Fin n => (X.presheaf.obj V : Type u)) i.as)
      naturality := fun V W g => by ext v; rfl })

noncomputable def isLimitPiPowCone : IsLimit (piPowCone X n) :=
  evaluationJointlyReflectsLimits _ (fun V =>
    { lift := fun s => AddCommGrpCat.ofHom (X := (s.pt : Type u)) (Y := Fin n → (X.presheaf.obj V : Type u))
        (AddMonoidHom.pi (fun i : Fin n =>
          (show (s.pt : Type u) →+ (X.presheaf.obj V : Type u) from (s.π.app ⟨i⟩).hom)))
      fac := fun s j => by
        obtain ⟨i⟩ := j
        ext x
        rfl
      uniq := fun s m h => by
        ext x
        funext i
        exact ConcreteCategory.congr_hom (h ⟨i⟩) x })

lemma isSheaf_piPowPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (piPowPresheaf X n).presheaf :=
  Sheaf.isSheaf_of_isLimit _ (piPowCone X n) (isLimitPiPowCone X n)

private noncomputable def _root_.AlgebraicGeometry.Scheme.Modules.piPow : X.Modules where
  val := piPowPresheaf X n
  isSheaf := isSheaf_piPowPresheaf X n

p2m_export "AlgebraicGeometry.Scheme.Modules" "piPow"

noncomputable def piPowπ (i : Fin n) : piPow X n ⟶ SheafOfModules.unit X.ringCatSheaf :=
  ⟨PresheafOfModules.homMk (M₂ := PresheafOfModules.unit _)
    { app := fun V => AddCommGrpCat.ofHom (X := Fin n → (X.presheaf.obj V : Type u))
        (Y := (X.presheaf.obj V : Type u))
        (Pi.evalAddMonoidHom (fun _ : Fin n => (X.presheaf.obj V : Type u)) i)
      naturality := fun V W g => by ext v; rfl }
    (fun V r v => rfl)⟩

lemma piPowπ_apply (i : Fin n) (V : X.Opensᵒᵖ) (v : Fin n → (X.presheaf.obj V : Type u)) :
    ((piPowπ X n i).val.app V (show (piPow X n).val.obj V from v) : X.presheaf.obj V) = v i := rfl

noncomputable def piPowι (i : Fin n) : SheafOfModules.unit X.ringCatSheaf ⟶ piPow X n :=
  ⟨PresheafOfModules.homMk (M₁ := PresheafOfModules.unit _)
    { app := fun V => AddCommGrpCat.ofHom (X := (X.presheaf.obj V : Type u))
        (Y := Fin n → (X.presheaf.obj V : Type u))
        (AddMonoidHom.single (fun _ : Fin n => (X.presheaf.obj V : Type u)) i)
      naturality := fun V W g => by
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (a : X.presheaf.obj V) => ?_)
        funext k
        change (Pi.single i (X.presheaf.map g a) : Fin n → X.presheaf.obj W) k =
          X.presheaf.map g ((Pi.single i a : Fin n → X.presheaf.obj V) k)
        simp only [Pi.single_apply]
        split_ifs <;> simp }
    (fun V (r : X.presheaf.obj V) (a : X.presheaf.obj V) => by
      funext k
      change (Pi.single i (r * a) : Fin n → X.presheaf.obj V) k =
        r * (Pi.single i a : Fin n → X.presheaf.obj V) k
      simp only [Pi.single_apply]
      split_ifs <;> simp)⟩

lemma piPowι_apply (i : Fin n) (V : X.Opensᵒᵖ) (a : (X.presheaf.obj V : Type u)) :
    ((piPowι X n i).val.app V (show (SheafOfModules.unit X.ringCatSheaf).val.obj V from a) :
      Fin n → X.presheaf.obj V) = Pi.single i a := rfl

noncomputable def piPowBicone :
    Bicone (fun _ : ULift.{u} (Fin n) => SheafOfModules.unit X.ringCatSheaf) where
  pt := piPow X n
  π j := piPowπ X n j.down
  ι j := piPowι X n j.down
  ι_π j j' := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun (a : X.presheaf.obj V) => ?_))
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl]
      change (Pi.single j.down a : Fin n → X.presheaf.obj V) j.down = a
      simp
    · rw [dif_neg h]
      have h' : j'.down ≠ j.down := fun e => h (ULift.ext _ _ e.symm)
      change (Pi.single j.down a : Fin n → X.presheaf.obj V) j'.down = (0 : X.presheaf.obj V)
      simp [h']

lemma piPowBicone_total :
    ∑ j : ULift.{u} (Fin n), (piPowBicone X n).π j ≫ (piPowBicone X n).ι j = 𝟙 (piPow X n) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun (v : Fin n → X.presheaf.obj V) => ?_))
  rw [SheafOfModules.sum_val, PresheafOfModules.sum_app, ModuleCat.hom_sum, LinearMap.sum_apply]
  change (∑ j : ULift.{u} (Fin n), (Pi.single j.down (v j.down) : Fin n → X.presheaf.obj V)) = v
  rw [Fintype.sum_equiv Equiv.ulift
    (fun j : ULift.{u} (Fin n) => (Pi.single j.down (v j.down) : Fin n → X.presheaf.obj V))
    (fun i : Fin n => Pi.single i (v i)) (fun _ => rfl)]
  exact Finset.univ_sum_single _

noncomputable def isBilimitPiPowBicone : (piPowBicone X n).IsBilimit :=
  isBilimitOfTotal _ (piPowBicone_total X n)

noncomputable def freeIsoPiPow : SheafOfModules.free.{u} (ULift.{u} (Fin n)) ≅ piPow X n :=
  IsColimit.coconePointUniqueUpToIso
    (SheafOfModules.isColimitFreeCofan.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin n)))
    (isBilimitPiPowBicone X n).isColimit

noncomputable def sheafificationUnitIso :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (PresheafOfModules.unit _) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
    (SheafOfModules.unit X.ringCatSheaf))

noncomputable def exteriorPowerFreeIso :
    (exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  (exteriorPower X n).mapIso (freeIsoPiPow X n) ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (PresheafOfModules.exteriorPowerPiPowIso X.sheaf.obj n) ≪≫
    sheafificationUnitIso X

theorem nonempty_exteriorPowerFreeIso :
    Nonempty ((exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  ⟨exteriorPowerFreeIso X n⟩

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.exteriorPower FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.PresheafOfModules"

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.AlgebraicGeometry in
theorem solution (X : Scheme.{u}) (n : ℕ) :
    Nonempty ((Scheme.Modules.exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPowerFreeIso X n
end S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_free_iso_unit (X : Scheme.{u}) (n : ℕ) :
    Nonempty ((Scheme.Modules.exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank
attribute [-simp] PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution {X : Scheme.{u}} {n : ℕ} {M : X.Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank n M) :
    Scheme.Modules.IsInvertible (Scheme.Modules.det n M) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hxU, ⟨e⟩⟩ := hM.exists_trivialization x
  obtain ⟨e₁⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_pullback_exteriorPower_iso_exteriorPower_pullback n U M
  obtain ⟨e₂⟩ := AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_free_iso_unit (U : Scheme.{u}) n
  exact ⟨U, hxU, ⟨e₁ ≪≫ (Scheme.Modules.exteriorPower (U : Scheme.{u}) n).mapIso e ≪≫ e₂⟩⟩
end S_AlgebraicGeometry_Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank
end FermatProofs
end
section
attribute [-simp] PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank {X : Scheme.{u}} {n : ℕ} {M : X.Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank n M) :
    Scheme.Modules.IsInvertible (Scheme.Modules.det n M) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_isInvertible_det_of_isLocallyFreeOfRank.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
attribute [-simp] PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u

theorem solution
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] :
    Scheme.Modules.IsLocallyFreeOfRank d f.kaehler ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 (f.topDifferentials d) := by
  have h1 : Scheme.Modules.IsLocallyFreeOfRank d f.kaehler := by
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hxU, e, he⟩ :=
      AlgebraicGeometry.Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension f d x
    exact ⟨U, hxU, AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis
      f.kaehler U e
        (AlgebraicGeometry.Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen f.kaehler e he)⟩
  refine ⟨h1, ?_⟩
  unfold AlgebraicGeometry.Scheme.Hom.topDifferentials
  exact (AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mpr
    (AlgebraicGeometry.Scheme.Modules.isInvertible_det_of_isLocallyFreeOfRank h1)
end S_AlgebraicGeometry_Scheme_Hom_isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies
attribute [-simp] AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq NeronModelInfra.specGenericFibreInclusion_eq NeronModelInfra.genericFibreRestrict_coe_comp_snd NeronModelInfra.genericFibreRestrict_coe_comp_fst PresheafOfModules.pushforwardCongr_inv_app_app_apply PresheafOfModules.pushforwardNatTrans_app_app_apply PresheafOfModules.pushforwardCongr_hom_app_app_apply SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Hom.isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) [SmoothOfRelativeDimension d f] :
    Scheme.Modules.IsLocallyFreeOfRank d f.kaehler ∧
      Scheme.Modules.IsLocallyFreeOfRank 1 (f.topDifferentials d) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isLocallyFreeOfRank_kaehler_and_topDifferentials_of_smoothOfRelativeDimension.solution
end
