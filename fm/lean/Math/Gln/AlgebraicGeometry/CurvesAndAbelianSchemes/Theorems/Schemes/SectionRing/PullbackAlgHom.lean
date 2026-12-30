import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.SectionRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.TensorHomTensorSectionsMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorUnitIsoUnitSectionMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Scheme Scheme.Modules Scheme.Modules.tensorPowAdd Scheme.Modules.tensorPowMapIso Scheme.Modules.pullbackTensorPowIso Scheme.Modules.pullbackTensorObjIso"
namespace MulMor
p2m_open "AlgebraicGeometry"

variable {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')

@[scoped simp] theorem tensorPowAdd_zero_hom (M : X.Modules) (m : ℕ) : (tensorPowAdd M m 0).hom = (ρ_ (M.tensorPow m)).hom := rfl
@[scoped simp] theorem tensorPowAdd_succ_hom (M : X.Modules) (m n : ℕ) :
    (tensorPowAdd M m (n + 1)).hom = (α_ (M.tensorPow m) (M.tensorPow n) M).inv ≫ (tensorPowAdd M m n).hom ▷ M := rfl
@[scoped simp] theorem tensorPowMapIso_zero_hom : (tensorPowMapIso e 0).hom = 𝟙 _ := rfl
@[scoped simp] theorem tensorPowMapIso_succ_hom (n : ℕ) : (tensorPowMapIso e (n + 1)).hom = ((tensorPowMapIso e n).hom ⊗ₘ e.hom) := rfl
@[scoped simp] theorem pullbackTensorPowIso_zero_hom :
    (pullbackTensorPowIso c L 0).hom = Functor.OplaxMonoidal.η (Scheme.Modules.pullback c) := rfl
@[scoped simp] theorem pullbackTensorPowIso_succ_hom (n : ℕ) :
    (pullbackTensorPowIso c L (n + 1)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow n) L ≫
        (pullbackTensorPowIso c L n).hom ▷ ((Scheme.Modules.pullback c).obj L) := rfl
@[scoped simp] theorem pullbackTensorObjIso_hom (M N : X.Modules) :
    (pullbackTensorObjIso c M N).hom = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) M N := rfl

theorem main (m n : ℕ) :
    (Scheme.Modules.pullback c).map (tensorPowAdd L m n).hom ≫
        ((pullbackTensorPowIso c L (m + n)).hom ≫ (tensorPowMapIso e (m + n)).hom) =
      (pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom ≫
        (((pullbackTensorPowIso c L m).hom ≫ (tensorPowMapIso e m).hom) ⊗ₘ
          ((pullbackTensorPowIso c L n).hom ≫ (tensorPowMapIso e n).hom)) ≫
        (tensorPowAdd L' m n).hom := by
  induction n with
  | zero =>
    show (Scheme.Modules.pullback c).map (ρ_ (L.tensorPow m)).hom ≫ (pullbackTensorPowIso c L m).hom ≫ (tensorPowMapIso e m).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow m) (𝟙_ _) ≫
        (((pullbackTensorPowIso c L m).hom ≫ (tensorPowMapIso e m).hom) ⊗ₘ
          (Functor.OplaxMonoidal.η (Scheme.Modules.pullback c) ≫ 𝟙 _)) ≫ (ρ_ (L'.tensorPow m)).hom
    rw [Functor.Monoidal.map_rightUnitor, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, Category.comp_id]
    rw [← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  | succ n ih =>
    show (Scheme.Modules.pullback c).map ((α_ (L.tensorPow m) (L.tensorPow n) L).inv ≫ (tensorPowAdd L m n).hom ▷ L) ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow (m + n)) L ≫
            (pullbackTensorPowIso c L (m + n)).hom ▷ (Scheme.Modules.pullback c).obj L) ≫
          ((tensorPowMapIso e (m + n)).hom ⊗ₘ e.hom)) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow m) (L.tensorPow n ⊗ L) ≫
        (((pullbackTensorPowIso c L m).hom ≫ (tensorPowMapIso e m).hom) ⊗ₘ
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback c) (L.tensorPow n) L ≫
              (pullbackTensorPowIso c L n).hom ▷ (Scheme.Modules.pullback c).obj L) ≫
            ((tensorPowMapIso e n).hom ⊗ₘ e.hom))) ≫
        ((α_ (L'.tensorPow m) (L'.tensorPow n) L').inv ≫ (tensorPowAdd L' m n).hom ▷ L')

    generalize (pullbackTensorPowIso c L m).hom = Pm, (tensorPowMapIso e m).hom = Tm,
      (pullbackTensorPowIso c L n).hom = Pn, (tensorPowMapIso e n).hom = Tn at ih ⊢
    generalize (pullbackTensorPowIso c L (m + n)).hom = Pmn, (tensorPowMapIso e (m + n)).hom = Tmn,
      (tensorPowAdd L m n).hom = a, (tensorPowAdd L' m n).hom = a' at ih ⊢
    rw [Functor.map_comp, Functor.Monoidal.map_associator_inv]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]
    have ih' := congrArg (fun φ => φ ▷ (Scheme.Modules.pullback c).obj L) ih
    simp only [pullbackTensorObjIso_hom, MonoidalCategory.comp_whiskerRight, Category.assoc] at ih'
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% ih']
    simp only [Functor.Monoidal.whiskerRight_μ_δ_assoc]
    congr 1
    symm
    rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange]
    rw [← MonoidalCategory.tensorHom_id (Pm ≫ Tm ⊗ₘ Pn ≫ Tn) ((Scheme.Modules.pullback c).obj L),
      ← MonoidalCategory.associator_inv_naturality_assoc]
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_id, Category.assoc, Category.comp_id, Category.id_comp]

end AlgebraicGeometry.MulMor
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry.MulMor"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.AlgebraicGeometry"

theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) :
    (Scheme.Modules.pullback c).map (Scheme.Modules.tensorPowAdd L m n).hom ≫
        (Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ Scheme.Modules.tensorPowMapIso e (m + n)).hom =
      (Scheme.Modules.pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom ≫
        ((Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom ⊗ₘ
          (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom) ≫
        (Scheme.Modules.tensorPowAdd L' m n).hom := by
  simp only [Iso.trans_hom]
  exact AlgebraicGeometry.MulMor.main c L L' e m n
end S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.Scheme.Modules.map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) :
    (Scheme.Modules.pullback c).map (Scheme.Modules.tensorPowAdd L m n).hom ≫
        (Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ Scheme.Modules.tensorPowMapIso e (m + n)).hom =
      (Scheme.Modules.pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom ≫
        ((Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom ⊗ₘ
          (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom) ≫
        (Scheme.Modules.tensorPowAdd L' m n).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) (s : Γ(L.tensorPow m, ⊤)) (t : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ Scheme.Modules.tensorPowMapIso e (m + n)).hom.app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow (m + n))).app ⊤)
          (((Scheme.Modules.tensorPowAdd L m n).hom.app ⊤) (Scheme.Modules.tensorSections s t)))
      = ((Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤)
          (Scheme.Modules.tensorSections
            (((Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow m)).app ⊤) s))
            (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) t))) := by
  have key := AlgebraicGeometry.Scheme.Modules.map_tensorPowAdd_hom_comp_pullbackTensorPowIso_tensorPowMapIso_hom c L L' e m n
  have h := congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤)
    (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t))) key
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at h
  have e1 : Scheme.Modules.pullbackLocalSection c ((Scheme.Modules.tensorPowAdd L m n).hom.app ⊤ (Scheme.Modules.tensorSections s t)) =
      ((Scheme.Modules.pullback c).map (Scheme.Modules.tensorPowAdd L m n).hom).app ⊤
        (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t)) :=
    Scheme.Modules.pullbackLocalSection_app c (Scheme.Modules.tensorPowAdd L m n).hom (Scheme.Modules.tensorSections s t)
  have e2 : (Scheme.Modules.pullbackTensorObjIso c (L.tensorPow m) (L.tensorPow n)).hom.app ⊤
        (Scheme.Modules.pullbackLocalSection c (Scheme.Modules.tensorSections s t)) =
      Scheme.Modules.tensorSections (Scheme.Modules.pullbackLocalSection c s) (Scheme.Modules.pullbackLocalSection c t) :=
    AlgebraicGeometry.Scheme.Modules.pullbackTensorObjIso_hom_app_pullbackLocalSection_monoidalV2 c s t
  have e3 := AlgebraicGeometry.Scheme.Modules.tensorHom_app_tensorSections_monoidalV2
    (Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom
    (Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom
    (U := ⊤) (Scheme.Modules.pullbackLocalSection c s) (Scheme.Modules.pullbackLocalSection c t)
  change (Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ Scheme.Modules.tensorPowMapIso e (m + n)).hom.app ⊤
      (Scheme.Modules.pullbackLocalSection c ((Scheme.Modules.tensorPowAdd L m n).hom.app ⊤ (Scheme.Modules.tensorSections s t))) =
    (Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤
      (Scheme.Modules.tensorSections
        ((Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom.app ⊤ (Scheme.Modules.pullbackLocalSection c s))
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤ (Scheme.Modules.pullbackLocalSection c t)))
  rw [e1, h, e2]
  exact congrArg ((Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤) e3
end S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (m n : ℕ) (s : Γ(L.tensorPow m, ⊤)) (t : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso c L (m + n) ≪≫ Scheme.Modules.tensorPowMapIso e (m + n)).hom.app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow (m + n))).app ⊤)
          (((Scheme.Modules.tensorPowAdd L m n).hom.app ⊤) (Scheme.Modules.tensorSections s t)))
      = ((Scheme.Modules.tensorPowAdd L' m n).hom.app ⊤)
          (Scheme.Modules.tensorSections
            (((Scheme.Modules.pullbackTensorPowIso c L m ≪≫ Scheme.Modules.tensorPowMapIso e m).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow m)).app ⊤) s))
            (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) t))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_unitSection

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L') :
    ((Scheme.Modules.pullbackTensorPowIso c L 0 ≪≫ Scheme.Modules.tensorPowMapIso e 0).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow 0)).app ⊤) (Scheme.Modules.unitSection ⊤))
      = Scheme.Modules.unitSection ⊤ := by
  have h := AlgebraicGeometry.Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection_monoidalV2 c (⊤ : X.Opens)
  rw [Scheme.Modules.pullbackLocalSection_def] at h
  simp only [Iso.trans_hom, Scheme.Modules.pullbackTensorPowIso, Scheme.Modules.tensorPowMapIso, Iso.refl_hom, Category.comp_id]
  exact h
end S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_unitSection
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_unitSection
    {X X' : Scheme.{u}} (c : X' ⟶ X) (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L') :
    ((Scheme.Modules.pullbackTensorPowIso c L 0 ≪≫ Scheme.Modules.tensorPowMapIso e 0).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow 0)).app ⊤) (Scheme.Modules.unitSection ⊤))
      = Scheme.Modules.unitSection ⊤ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_unitSection.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_baseScalar_smul

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (n : ℕ) (a : S) (s : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (GradedOAlgebra.baseScalar f a • s))
      = GradedOAlgebra.baseScalar f' (algebraMap S S' a) • ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) s) := by

  have key : c.appTop.hom (GradedOAlgebra.baseScalar f a) = GradedOAlgebra.baseScalar f' (algebraMap S S' a) := by
    simp only [GradedOAlgebra.baseScalar]
    have h1 : c.appTop.hom (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)) =
        (c ≫ f).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a) := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [h1, hc.w, Scheme.Hom.comp_appTop]
    change f'.appTop.hom ((Spec.map (CommRingCat.ofHom (algebraMap S S'))).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom a)) = _
    congr 1
    have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap S S'))
    have h3 := congrArg (fun φ => φ.hom a) h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
    exact h3.symm

  change ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
      (Scheme.Modules.pullbackLocalSection c (GradedOAlgebra.baseScalar f a • s)) =
    GradedOAlgebra.baseScalar f' (algebraMap S S' a) •
      ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
        (Scheme.Modules.pullbackLocalSection c s)
  rw [Scheme.Modules.pullbackLocalSection_smul]
  exact (Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom)
    (U := ⊤) (c.appTop.hom (GradedOAlgebra.baseScalar f a)) (Scheme.Modules.pullbackLocalSection c s)).trans (by rw [key])
end S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_baseScalar_smul
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_baseScalar_smul
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (n : ℕ) (a : S) (s : Γ(L.tensorPow n, ⊤)) :
    ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (GradedOAlgebra.baseScalar f a • s))
      = GradedOAlgebra.baseScalar f' (algebraMap S S' a) • ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤) ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) s) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_app_pullbackTensorPowIso_tensorPowMapIso_baseScalar_smul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_apply_eq_pullback_of_isPullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

theorem solution
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι') :
    ∃ (θ : R →ₐ[S] R') (hθdeg : ∀ n, ∀ x ∈ 𝓡 n, θ x ∈ 𝓡' n),
      ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨θ x, hθdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by
  classical

  let Φ : ∀ n : ℕ, Γ(L.tensorPow n, ⊤) →+ Γ(L'.tensorPow n, ⊤) := fun n =>
    (((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤).hom).comp
      ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤).hom)
  have Φ_add : ∀ (n : ℕ) (s t : Γ(L.tensorPow n, ⊤)), Φ n (s + t) = Φ n s + Φ n t :=
    fun n s t => (Φ n).map_add s t
  have inj : ∀ n : ℕ, Function.Injective (ι' n) := fun n => (hR'.bijective n).1

  let E : ∀ n : ℕ, ↥(𝓡' n) ≃ Γ(L'.tensorPow n, ⊤) := fun n => Equiv.ofBijective (ι' n) (hR'.bijective n)
  let θ₀ : ∀ n : ℕ, ↥(𝓡 n) → ↥(𝓡' n) := fun n x => (E n).symm (Φ n (ι n x))
  have hθ₀ : ∀ (n : ℕ) (x : 𝓡 n), ι' n (θ₀ n x) = Φ n (ι n x) := fun n x =>
    Equiv.ofBijective_apply_symm_apply (ι' n) (hR'.bijective n) (Φ n (ι n x))
  have θ₀_add : ∀ (n : ℕ) (x y : 𝓡 n), θ₀ n (x + y) = θ₀ n x + θ₀ n y := by
    intro n x y
    apply inj n
    rw [hθ₀ n (x + y), hR.map_add, Φ_add, hR'.map_add, hθ₀ n x, hθ₀ n y]
  have θ₀_smul : ∀ (n : ℕ) (a : S) (x : 𝓡 n), θ₀ n (a • x) = algebraMap S S' a • θ₀ n x := by
    intro n a x
    apply inj n
    rw [hθ₀ n (a • x), hR.map_smul, hR'.map_smul, hθ₀ n x]
    exact AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_baseScalar_smul S' f f' c hc L L' e n a (ι n x)
  have θ₀_mul : ∀ (m n : ℕ) (x : 𝓡 m) (y : 𝓡 n),
      (θ₀ (m + n) ⟨(x : R) * y, SetLike.GradedMul.mul_mem x.2 y.2⟩ : R') = (θ₀ m x : R') * θ₀ n y := by
    intro m n x y
    have h : θ₀ (m + n) ⟨(x : R) * y, SetLike.GradedMul.mul_mem x.2 y.2⟩ =
        ⟨(θ₀ m x : R') * θ₀ n y, SetLike.GradedMul.mul_mem (θ₀ m x).2 (θ₀ n y).2⟩ := by
      apply inj (m + n)
      rw [hθ₀ (m + n), hR.map_mul, hR'.map_mul, hθ₀ m x, hθ₀ n y]
      exact AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_tensorPowAdd_tensorSections c L L' e m n (ι m x) (ι n y)
    exact congrArg Subtype.val h
  have θ₀_one : θ₀ 0 ⟨1, SetLike.GradedOne.one_mem⟩ = ⟨1, SetLike.GradedOne.one_mem⟩ := by
    apply inj 0
    rw [hθ₀ 0, hR.map_one, hR'.map_one]
    exact AlgebraicGeometry.Scheme.Modules.app_pullbackTensorPowIso_tensorPowMapIso_unitSection c L L' e

  let θl : ∀ n : ℕ, ↥(𝓡 n) →ₗ[S] R' := fun n =>
    { toFun := fun x => (θ₀ n x : R')
      map_add' := fun x y => by
        simp only [θ₀_add, Submodule.coe_add]
      map_smul' := fun a x => by
        change (θ₀ n (a • x) : R') = a • (θ₀ n x : R')
        rw [θ₀_smul, Submodule.coe_smul, algebraMap_smul] }
  let θlin : R →ₗ[S] R' :=
    DirectSum.toModule S ℕ R' θl ∘ₗ (DirectSum.decomposeLinearEquiv 𝓡).toLinearMap
  have hθlin : ∀ (n : ℕ) (x : 𝓡 n), θlin (x : R) = (θ₀ n x : R') := by
    intro n x
    show DirectSum.toModule S ℕ R' θl (DirectSum.decomposeLinearEquiv 𝓡 (x : R)) = (θ₀ n x : R')
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
    rfl
  have θlin_one : θlin 1 = 1 := by
    change θlin ((⟨1, SetLike.GradedOne.one_mem⟩ : 𝓡 0) : R) = 1
    rw [hθlin, θ₀_one]
  have θlin_mul : ∀ x y : R, θlin (x * y) = θlin x * θlin y := by
    intro x y
    refine DirectSum.Decomposition.inductionOn 𝓡 ?_ (fun {m} x' => ?_) ?_ x
    · simp only [zero_mul, _root_.map_zero]
    · refine DirectSum.Decomposition.inductionOn 𝓡 ?_ (fun {n} y' => ?_) ?_ y
      · simp only [mul_zero, _root_.map_zero]
      · change θlin ((⟨(x' : R) * y', SetLike.GradedMul.mul_mem x'.2 y'.2⟩ : 𝓡 (m + n)) : R) =
          θlin (x' : R) * θlin (y' : R)
        rw [hθlin, hθlin, hθlin]
        exact θ₀_mul m n x' y'
      · intro y₁ y₂ h₁ h₂
        simp only [mul_add, _root_.map_add, h₁, h₂]
    · intro x₁ x₂ h₁ h₂
      simp only [add_mul, _root_.map_add, h₁, h₂]

  let θ : R →ₐ[S] R' := AlgHom.ofLinearMap θlin θlin_one θlin_mul
  have hθ : ∀ (n : ℕ) (x : 𝓡 n), θ (x : R) = (θ₀ n x : R') := fun n x => hθlin n x
  have hθdeg : ∀ n, ∀ x ∈ 𝓡 n, θ x ∈ 𝓡' n := by
    intro n x hx
    change θ ((⟨x, hx⟩ : 𝓡 n) : R) ∈ 𝓡' n
    rw [hθ]
    exact (θ₀ n ⟨x, hx⟩).2
  refine ⟨θ, hθdeg, fun n x => ?_⟩
  have hx : (⟨θ x, hθdeg n x x.2⟩ : 𝓡' n) = θ₀ n x := Subtype.ext (hθ n x)
  rw [hx]
  exact hθ₀ n x
end S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_apply_eq_pullback_of_isPullback
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem AlgebraicGeometry.GradedOAlgebra.IsSectionRing.exists_algHom_apply_eq_pullback_of_isPullback
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (L' : X'.Modules) (e : (Scheme.Modules.pullback c).obj L ≅ L')
    (R : Type u) [CommRing R] [Algebra S R] (𝓡 : ℕ → Submodule S R) [GradedAlgebra 𝓡]
    (ι : ∀ n : ℕ, 𝓡 n → Γ(L.tensorPow n, ⊤)) (hR : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f L R 𝓡 ι)
    (R' : Type u) [CommRing R'] [Algebra S' R'] [Algebra S R'] [IsScalarTower S S' R']
    (𝓡' : ℕ → Submodule S' R') [GradedAlgebra 𝓡']
    (ι' : ∀ n : ℕ, 𝓡' n → Γ(L'.tensorPow n, ⊤)) (hR' : AlgebraicGeometry.GradedOAlgebra.IsSectionRing f' L' R' 𝓡' ι') :
    ∃ (θ : R →ₐ[S] R') (hθdeg : ∀ n, ∀ x ∈ 𝓡 n, θ x ∈ 𝓡' n),
      ∀ (n : ℕ) (x : 𝓡 n), ι' n ⟨θ x, hθdeg n x x.2⟩ =
        ((Scheme.Modules.pullbackTensorPowIso c L n ≪≫ Scheme.Modules.tensorPowMapIso e n).hom.app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (L.tensorPow n)).app ⊤) (ι n x)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_GradedOAlgebra_IsSectionRing_exists_algHom_apply_eq_pullback_of_isPullback.solution
end
