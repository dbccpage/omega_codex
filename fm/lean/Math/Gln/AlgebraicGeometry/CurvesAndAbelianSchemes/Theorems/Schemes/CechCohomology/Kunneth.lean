import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.AffineBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.AffineSectionsTensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FibreProductAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.DoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CechBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.BoundedCochainTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.TotalCohomologyOfLevelwiseEquivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Algebra.DoubleComplexTotalCohomologyProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DoubleComplexProductCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.FinrankIsoPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_baseChange_sections_linearEquiv_pullback_of_le
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module
attribute [-instance] TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Opposite

namespace OpenImmersionPullbackSections

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] (N : Y.Modules)

noncomputable def sec (V : X.Opens) : Γ(N, i ''ᵁ V) → Γ((Scheme.Modules.pullback i).obj N, V) :=
  fun x => ((Scheme.Modules.restrictFunctorIsoPullback i).hom.app N).app V x

noncomputable def secInv (V : X.Opens) : Γ((Scheme.Modules.pullback i).obj N, V) → Γ(N, i ''ᵁ V) :=
  fun y => ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N).app V y

theorem secInv_sec (V : X.Opens) (x : Γ(N, i ''ᵁ V)) : secInv i N V (sec i N V x) = x := by
  show (((Scheme.Modules.restrictFunctorIsoPullback i).hom.app N).app V ≫
    ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N).app V) x = x
  rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
  rfl

theorem sec_secInv (V : X.Opens) (y : Γ((Scheme.Modules.pullback i).obj N, V)) : sec i N V (secInv i N V y) = y := by
  show (((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N).app V ≫
    ((Scheme.Modules.restrictFunctorIsoPullback i).hom.app N).app V) y = y
  rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app]
  rfl

theorem sec_add (V : X.Opens) (x x' : Γ(N, i ''ᵁ V)) : sec i N V (x + x') = sec i N V x + sec i N V x' :=
  map_add (((Scheme.Modules.restrictFunctorIsoPullback i).hom.app N).app V).hom x x'

theorem secInv_add (V : X.Opens) (y y' : Γ((Scheme.Modules.pullback i).obj N, V)) :
    secInv i N V (y + y') = secInv i N V y + secInv i N V y' :=
  map_add (((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N).app V).hom y y'

theorem secInv_smul (V : X.Opens) (r : Γ(X, V)) (y : Γ((Scheme.Modules.pullback i).obj N, V)) :
    secInv i N V (r • y) = (i.appIso V).inv r • secInv i N V y :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N) r y

theorem map_secInv {V V' : X.Opens} (j : V ⟶ V') (y : Γ((Scheme.Modules.pullback i).obj N, V')) :
    N.presheaf.map (i.opensFunctor.map j).op (secInv i N V' y) =
      secInv i N V (((Scheme.Modules.pullback i).obj N).presheaf.map j.op y) := by
  have h := ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app N).mapPresheaf.naturality j.op
  have h2 := ConcreteCategory.congr_hom h y
  simp only [CategoryTheory.comp_apply, Scheme.Modules.mapPresheaf_app] at h2
  exact h2.symm

theorem sec_restrict_eq_pullbackLocalSection (U : Y.Opens) (s : Γ(N, U)) :
    sec i N (i ⁻¹ᵁ U) (N.presheaf.map (homOfLE (i.image_preimage_le U)).op s) =
      Scheme.Modules.pullbackLocalSection i s := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction i) N
  have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ U s) h
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app] at h2
  exact h2

theorem secInv_pullbackLocalSection (U : Y.Opens) (s : Γ(N, U)) :
    secInv i N (i ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection i s) =
      N.presheaf.map (homOfLE (i.image_preimage_le U)).op s := by
  rw [← sec_restrict_eq_pullbackLocalSection, secInv_sec]

theorem map_map_apply {Z : Scheme.{u}} (M : Z.Modules) {U V W : Z.Opens} (f : U ⟶ V) (g : V ⟶ W) (x : Γ(M, W)) :
    M.presheaf.map f.op (M.presheaf.map g.op x) = M.presheaf.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp]; rfl

end OpenImmersionPullbackSections

theorem solution
    {X Z : Scheme.{u}} (p : Z ⟶ X) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (U : X.Opens) (hU : IsAffineOpen U) (W : Z.Opens) (hW : IsAffineOpen W) (hWU : W ≤ p ⁻¹ᵁ U) :
    letI := (p.appLE U W hWU).hom.toAlgebra
    ∃ β : Γ(Z, W) ⊗[Γ(X, U)] Γ(L, U) ≃ₗ[Γ(Z, W)] Γ((Scheme.Modules.pullback p).obj L, W),
      ∀ s : Γ(L, U), β (1 ⊗ₜ s) =
        ((Scheme.Modules.pullback p).obj L).presheaf.map (homOfLE hWU).op (Scheme.Modules.pullbackLocalSection p s) := by
  classical
  letI algZW : Algebra Γ(X, U) Γ(Z, W) := (p.appLE U W hWU).hom.toAlgebra
  haveI : IsAffine (W : Scheme.{u}) := hW

  have hmemW : ∀ x : (W : Scheme.{u}), W.ι.base x ∈ (W : Set Z) := by
    intro x
    have : W.ι.base x ∈ Set.range W.ι.base := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hV₀ : (W.ι ≫ p) ⁻¹ᵁ U = ⊤ := by
    apply top_le_iff.mp
    intro x _
    show (W.ι ≫ p).base x ∈ (U : Set X)
    exact hWU (hmemW x)
  have hV : W.ι ''ᵁ ((W.ι ≫ p) ⁻¹ᵁ U) = W := by
    rw [hV₀]; exact Scheme.Opens.ι_image_top W
  have hpU' : IsAffineOpen ((W.ι ≫ p) ⁻¹ᵁ U) := by
    rw [hV₀]; exact isAffineOpen_top _

  obtain ⟨β₀, hβ₀⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback (W.ι ≫ p) hL U hU hpU'
  letI algB₀ : Algebra Γ(X, U) Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U) := ((W.ι ≫ p).app U).hom.toAlgebra

  have hleV : (W.ι ≫ p) ⁻¹ᵁ U ≤ W.ι ⁻¹ᵁ W := by rw [Scheme.Opens.ι_preimage_self]; exact le_top
  let ρh : Γ(Z, W) ⟶ Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U) := W.ι.appLE W ((W.ι ≫ p) ⁻¹ᵁ U) hleV
  have hρh : Z.presheaf.map (homOfLE hV.le).op ≫ (W.ι.appIso ((W.ι ≫ p) ⁻¹ᵁ U)).hom = ρh := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  have hρbij : Function.Bijective ρh := by
    rw [← hρh]
    haveI : IsIso (Z.presheaf.map (homOfLE hV.le).op) := by
      have : homOfLE hV.le = eqToHom hV := Subsingleton.elim _ _
      rw [this, eqToHom_op]; infer_instance
    exact ConcreteCategory.bijective_of_isIso _
  let ρ : Γ(Z, W) ≃+* Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U) := RingEquiv.ofBijective ρh.hom hρbij
  have hρ_alg : ∀ a : Γ(X, U), ρ (p.appLE U W hWU a) = (W.ι ≫ p).app U a := by
    intro a
    show (p.appLE U W hWU ≫ W.ι.appLE W ((W.ι ≫ p) ⁻¹ᵁ U) hleV) a = (W.ι ≫ p).app U a
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.app_eq_appLE]

  have hρ_symm : ∀ c : Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U),
      Z.presheaf.map (homOfLE hV.ge).op ((W.ι.appIso ((W.ι ≫ p) ⁻¹ᵁ U)).inv c) = ρ.symm c := by
    intro c
    apply ρ.injective
    rw [RingEquiv.apply_symm_apply]
    show (((W.ι.appIso ((W.ι ≫ p) ⁻¹ᵁ U)).inv ≫ Z.presheaf.map (homOfLE hV.ge).op) ≫ ρh) c = c
    rw [← hρh, Category.assoc, ← Category.assoc (Z.presheaf.map _), ← Functor.map_comp, ← op_comp,
      show homOfLE hV.le ≫ homOfLE hV.ge = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id]
    rfl

  let N : Z.Modules := (Scheme.Modules.pullback p).obj L
  let T : Γ((Scheme.Modules.pullback (W.ι ≫ p)).obj L, (W.ι ≫ p) ⁻¹ᵁ U) → Γ(N, W) := fun y =>
    N.presheaf.map (homOfLE hV.ge).op
      (OpenImmersionPullbackSections.secInv W.ι N ((W.ι ≫ p) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackComp W.ι p).inv.app L).app ((W.ι ≫ p) ⁻¹ᵁ U) y))

  have hTbij : Function.Bijective T := by
    refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
    · haveI : IsIso (N.presheaf.map (homOfLE hV.ge).op) := by
        have : homOfLE hV.ge = eqToHom hV.symm := Subsingleton.elim _ _
        rw [this, eqToHom_op]; infer_instance
      exact ConcreteCategory.bijective_of_isIso _
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨OpenImmersionPullbackSections.sec W.ι N _, fun y => OpenImmersionPullbackSections.sec_secInv W.ι N _ y, fun x => OpenImmersionPullbackSections.secInv_sec W.ι N _ x⟩
    · exact ConcreteCategory.bijective_of_isIso _

  have hTadd : ∀ y y', T (y + y') = T y + T y' := by
    intro y y'
    simp only [T]
    rw [map_add]
    erw [OpenImmersionPullbackSections.secInv_add]
    rw [map_add]
  have hTsmul : ∀ (c : Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U)) (y), T (c • y) = ρ.symm c • T y := by
    intro c y
    simp only [T]
    rw [Scheme.Modules.Hom.app_smul]
    erw [OpenImmersionPullbackSections.secInv_smul]
    rw [Scheme.Modules.map_smul, hρ_symm]

  have hTpls : ∀ s : Γ(L, U), T (Scheme.Modules.pullbackLocalSection (W.ι ≫ p) s) =
      N.presheaf.map (homOfLE hWU).op (Scheme.Modules.pullbackLocalSection p s) := by
    intro s
    simp only [T]
    have h1 : ((Scheme.Modules.pullbackComp W.ι p).inv.app L).app ((W.ι ≫ p) ⁻¹ᵁ U)
        (Scheme.Modules.pullbackLocalSection (W.ι ≫ p) s) =
        Scheme.Modules.pullbackLocalSection W.ι (Scheme.Modules.pullbackLocalSection p s) := by
      rw [← AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection W.ι p L U s]
      show (((Scheme.Modules.pullbackComp W.ι p).hom.app L).app _ ≫
        ((Scheme.Modules.pullbackComp W.ι p).inv.app L).app _) _ = _
      rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
      rfl
    rw [h1]
    erw [OpenImmersionPullbackSections.secInv_pullbackLocalSection W.ι N (p ⁻¹ᵁ U)]
    erw [OpenImmersionPullbackSections.map_map_apply]
    congr 2

  letI modN : Module Γ(X, U) Γ(N, W) := Module.compHom _ (p.appLE U W hWU).hom
  haveI : IsScalarTower Γ(X, U) Γ(Z, W) Γ(N, W) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : Γ(L, U) →ₗ[Γ(X, U)] Γ(N, W) :=
    { toFun := fun s => N.presheaf.map (homOfLE hWU).op (Scheme.Modules.pullbackLocalSection p s)
      map_add' := fun s s' => by rw [Scheme.Modules.pullbackLocalSection_add, map_add]
      map_smul' := fun a s => by
        rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.map_smul]
        rfl }
  let β : Γ(Z, W) ⊗[Γ(X, U)] Γ(L, U) →ₗ[Γ(Z, W)] Γ(N, W) := f.liftBaseChange Γ(Z, W)
  have hβ : ∀ (b : Γ(Z, W)) (s : Γ(L, U)), β (b ⊗ₜ s) =
      b • N.presheaf.map (homOfLE hWU).op (Scheme.Modules.pullbackLocalSection p s) :=
    fun b s => LinearMap.liftBaseChange_tmul _ _ _ _

  let ρₗ : Γ(Z, W) ≃ₗ[Γ(X, U)] Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U) :=
    { ρ with
      map_smul' := fun a b => by
        show ρ (p.appLE U W hWU a * b) = (W.ι ≫ p).app U a * ρ b
        rw [map_mul, hρ_alg] }
  let Φ : Γ(Z, W) ⊗[Γ(X, U)] Γ(L, U) → Γ(N, W) :=
    fun x => T (β₀ (TensorProduct.congr ρₗ (LinearEquiv.refl _ _) x))
  have hΦbij : Function.Bijective Φ :=
    hTbij.comp (β₀.bijective.comp (TensorProduct.congr ρₗ (LinearEquiv.refl _ _)).bijective)
  have hT0 : T 0 = 0 := by
    have h := hTadd 0 0
    rw [zero_add] at h
    exact (left_eq_add.mp h)
  have hβΦ : ∀ x, β x = Φ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [Φ]; rw [map_zero, map_zero, map_zero, hT0]
    | tmul b s =>
      simp only [Φ]
      rw [hβ, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        show (ρₗ b) ⊗ₜ[Γ(X, U)] s = ρ b • ((1 : Γ(↑W, (W.ι ≫ p) ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] s) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl,
        map_smul, hβ₀, hTsmul, RingEquiv.symm_apply_apply]
      congr 1
      exact (hTpls s).symm
    | add x y hx hy => simp only [Φ] at hx hy ⊢; rw [map_add, hx, hy, map_add, map_add, hTadd]

  refine ⟨LinearEquiv.ofBijective β (by rw [show (β : _ → _) = Φ from funext hβΦ]; exact hΦbij), fun s => ?_⟩
  show β (1 ⊗ₜ s) = _
  rw [hβ, one_smul]
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_baseChange_sections_linearEquiv_pullback_of_le
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module
attribute [-instance] TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Opposite

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback_of_le
    {X Z : Scheme.{u}} (p : Z ⟶ X) {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (U : X.Opens) (hU : IsAffineOpen U) (W : Z.Opens) (hW : IsAffineOpen W) (hWU : W ≤ p ⁻¹ᵁ U) :
    letI := (p.appLE U W hWU).hom.toAlgebra
    ∃ β : Γ(Z, W) ⊗[Γ(X, U)] Γ(L, U) ≃ₗ[Γ(Z, W)] Γ((Scheme.Modules.pullback p).obj L, W),
      ∀ s : Γ(L, U), β (1 ⊗ₜ s) =
        ((Scheme.Modules.pullback p).obj L).presheaf.map (homOfLE hWU).op (Scheme.Modules.pullbackLocalSection p s) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_baseChange_sections_linearEquiv_pullback_of_le.solution
end
section
namespace FermatProofs.S_TensorProduct_exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective

set_option autoImplicit false

universe u

open TensorProduct

namespace BaseChangeTensorEquiv

variable {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A C] [Algebra B C]
    [IsScalarTower k A C] [IsScalarTower k B C]
    (P : Type u) [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (Q : Type u) [AddCommGroup Q] [Module B Q] [Module k Q] [IsScalarTower k B Q]

scoped instance instSMulCommAB : SMulCommClass A B C :=
  ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩

scoped instance smulCommClass_swap : SMulCommClass B A C :=
  ⟨fun b a c => by simp only [Algebra.smul_def]; ring⟩

noncomputable def E1 : (C ⊗[A] P) ⊗[C] (C ⊗[B] Q) ≃ₗ[C] (C ⊗[A] P) ⊗[B] Q :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange B C C (C ⊗[A] P) Q

noncomputable def E2 : (C ⊗[A] P) ⊗[B] Q ≃ₗ[C] (C ⊗[B] Q) ⊗[A] P :=
  TensorProduct.AlgebraTensorModule.rightComm B A C C P Q

noncomputable def ee (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b) :
    A ⊗[k] B ≃ₐ[k] C :=
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A C) (IsScalarTower.toAlgHom k B C) (fun _ _ => .all _ _))
    (by
      have : (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A C) (IsScalarTower.toAlgHom k B C)
          (fun _ _ => .all _ _)).toLinearMap = Φ.toLinearMap := by
        ext a b
        simp [hΦ]
      have h2 : ⇑(Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A C) (IsScalarTower.toAlgHom k B C)
          (fun _ _ => .all _ _)) = ⇑Φ := by
        have := congrArg (fun (f : A ⊗[k] B →ₗ[k] C) => ⇑f) this
        simpa using this
      rw [h2]; exact Φ.bijective)

theorem ee_tmul (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)
    (a : A) (b : B) : ee Φ hΦ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b := by
  simp [ee]

theorem tensorEquiv_symm_algebraMap_left (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)
    (a : A) : (ee Φ hΦ).symm (algebraMap A C a) = a ⊗ₜ 1 := by
  rw [AlgEquiv.symm_apply_eq, ee_tmul, map_one, mul_one]

theorem tensorEquiv_symm_algebraMap_right (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)
    (b : B) : (ee Φ hΦ).symm (algebraMap B C b) = 1 ⊗ₜ b := by
  rw [AlgEquiv.symm_apply_eq, ee_tmul, map_one, one_mul]

noncomputable def psi (q : Q) : A ⊗[k] B →ₗ[k] A ⊗[k] Q :=
  TensorProduct.map LinearMap.id ((LinearMap.toSpanSingleton B Q q).restrictScalars k)

theorem psi_tmul (q : Q) (a : A) (b : B) : psi (A := A) (k := k) Q q (a ⊗ₜ b) = a ⊗ₜ (b • q) := by
  simp [psi, LinearMap.toSpanSingleton_apply]

theorem psi_add (q q' : Q) (x : A ⊗[k] B) : psi (A := A) Q (q + q') x = psi Q q x + psi Q q' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [psi_tmul, smul_add, tmul_add]
  | add x y hx hy => simp [map_add, hx, hy]; abel

theorem psi_mul_tmul (q : Q) (a' : A) (b' : B) (x : A ⊗[k] B) :
    psi (A := A) Q q ((a' ⊗ₜ b') * x) = a' • psi Q (b' • q) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, psi_tmul, psi_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_smul,
      smul_comm b b' q]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, smul_add]

section E3
variable (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)

noncomputable def u0 : C →+ Q →+ A ⊗[k] Q where
  toFun c :=
    { toFun := fun q => psi Q q ((ee Φ hΦ).symm c)
      map_zero' := by
        have : psi (A := A) (k := k) (B := B) Q (0 : Q) = 0 := by
          ext a b; simp [psi_tmul]
        simp [this]
      map_add' := fun q q' => psi_add Q q q' _ }
  map_zero' := by ext q; simp
  map_add' c c' := by ext q; simp [map_add]

theorem u0_apply (c : C) (q : Q) : u0 Q Φ hΦ c q = psi Q q ((ee Φ hΦ).symm c) := rfl

noncomputable def uu : C ⊗[B] Q →+ A ⊗[k] Q :=
  TensorProduct.liftAddHom (u0 Q Φ hΦ) (fun b c q => by
    rw [u0_apply, u0_apply, Algebra.smul_def, map_mul, tensorEquiv_symm_algebraMap_right, psi_mul_tmul, one_smul])

theorem uu_tmul_eq_psi (c : C) (q : Q) : uu Q Φ hΦ (c ⊗ₜ q) = psi Q q ((ee Φ hΦ).symm c) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

theorem uu_algebraMap_tmul_eq_tmul (a : A) (q : Q) : uu Q Φ hΦ (algebraMap A C a ⊗ₜ q) = a ⊗ₜ q := by
  rw [uu_tmul_eq_psi, tensorEquiv_symm_algebraMap_left, psi_tmul, one_smul]

noncomputable def vv : A ⊗[k] Q →ₗ[k] C ⊗[B] Q :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a q => algebraMap A C a ⊗ₜ[B] q)
    (fun a a' q => by simp [add_tmul])
    (fun r a q => by
      rw [← IsScalarTower.coe_toAlgHom' k A C, map_smul, smul_tmul'])
    (fun a q q' => by simp [tmul_add])
    (fun r a q => by
      rw [← algebraMap_smul B r q, tmul_smul, algebraMap_smul]))

theorem vv_tmul_eq_algebraMap_tmul (a : A) (q : Q) : vv Q (a ⊗ₜ[k] q) = algebraMap A C a ⊗ₜ[B] q := by
  simp [vv]

theorem uu_vv (z : A ⊗[k] Q) : uu Q Φ hΦ (vv Q z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a q => rw [vv_tmul_eq_algebraMap_tmul, uu_algebraMap_tmul_eq_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem vv_psi_eq_tmul (q : Q) (x : A ⊗[k] B) : vv Q (psi Q q x) = (ee Φ hΦ x) ⊗ₜ[B] q := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [psi_tmul, vv_tmul_eq_algebraMap_tmul, ee_tmul Φ hΦ, tmul_smul, smul_tmul', Algebra.smul_def, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, add_tmul, hx, hy]

theorem vv_uu (z : C ⊗[B] Q) : vv Q (uu Q Φ hΦ z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c q => rw [uu_tmul_eq_psi, vv_psi_eq_tmul Q Φ hΦ, AlgEquiv.apply_symm_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem uu_smul (a : A) (z : C ⊗[B] Q) : uu Q Φ hΦ (a • z) = a • uu Q Φ hΦ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c q =>
    rw [TensorProduct.smul_tmul', uu_tmul_eq_psi, uu_tmul_eq_psi, Algebra.smul_def, map_mul, tensorEquiv_symm_algebraMap_left, psi_mul_tmul,
      one_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

noncomputable def E3 : C ⊗[B] Q ≃ₗ[A] A ⊗[k] Q where
  toFun := uu Q Φ hΦ
  map_add' := map_add _
  map_smul' := fun a z => uu_smul Q Φ hΦ a z
  invFun := vv Q
  left_inv := vv_uu Q Φ hΦ
  right_inv := uu_vv Q Φ hΦ

theorem E3_apply (z : C ⊗[B] Q) : E3 Q Φ hΦ z = uu Q Φ hΦ z := rfl

noncomputable def E4 : (C ⊗[B] Q) ⊗[A] P ≃ₗ[A] P ⊗[k] Q :=
  (TensorProduct.congr (E3 Q Φ hΦ) (LinearEquiv.refl A P)) ≪≫ₗ TensorProduct.comm A _ P ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange k A A P Q

theorem E4_tmul (p : P) (q : Q) : E4 P Q Φ hΦ (((1 : C) ⊗ₜ[B] q) ⊗ₜ[A] p) = p ⊗ₜ q := by
  simp only [E4, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
    E3_apply]
  rw [show (1 : C) = algebraMap A C 1 from (map_one _).symm, uu_algebraMap_tmul_eq_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

end E3

end BaseChangeTensorEquiv
p2m_reactivate "FermatProofs.S_TensorProduct_exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective.BaseChangeTensorEquiv"

open BaseChangeTensorEquiv in
theorem solution
    {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A C] [Algebra B C]
    [IsScalarTower k A C] [IsScalarTower k B C]
    (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)
    (P : Type u) [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (Q : Type u) [AddCommGroup Q] [Module B Q] [Module k Q] [IsScalarTower k B Q] :
    ∃ g : (C ⊗[A] P) ⊗[C] (C ⊗[B] Q) ≃+ P ⊗[k] Q,
      ∀ (p : P) (q : Q), g (((1 : C) ⊗ₜ[A] p) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] q)) = p ⊗ₜ[k] q := by
  refine ⟨((E1 P Q).toAddEquiv.trans (E2 P Q).toAddEquiv).trans (E4 P Q Φ hΦ).toAddEquiv, fun p q => ?_⟩
  show E4 P Q Φ hΦ (E2 P Q (E1 P Q (((1 : C) ⊗ₜ[A] p) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] q)))) = p ⊗ₜ[k] q
  rw [E1, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul, E2,
    TensorProduct.AlgebraTensorModule.rightComm_tmul, E4_tmul]
end S_TensorProduct_exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem TensorProduct.exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective
    {k A B C : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A C] [Algebra B C]
    [IsScalarTower k A C] [IsScalarTower k B C]
    (Φ : A ⊗[k] B ≃ₗ[k] C) (hΦ : ∀ (a : A) (b : B), Φ (a ⊗ₜ b) = algebraMap A C a * algebraMap B C b)
    (P : Type u) [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (Q : Type u) [AddCommGroup Q] [Module B Q] [Module k Q] [IsScalarTower k B Q] :
    ∃ g : (C ⊗[A] P) ⊗[C] (C ⊗[B] Q) ≃+ P ⊗[k] Q,
      ∀ (p : P) (q : Q), g (((1 : C) ⊗ₜ[A] p) ⊗ₜ[C] ((1 : C) ⊗ₜ[B] q)) = p ⊗ₜ[k] q := by p2m_exact_reverting @_root_.FermatProofs.S_TensorProduct_exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_tensorProduct_sections_linearEquiv_sections_box_natural_of_isInvertible
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TensorProduct Opposite"

set_option maxHeartbeats 1600000

noncomputable section

namespace L4Box

p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicGeometry.Scheme.Modules"

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (G : Y.Modules)

abbrev box (U : X.Opens) (V : Y.Opens) : (pullback πX πY).Opens :=
  pullback.fst πX πY ⁻¹ᵁ U ⊓ pullback.snd πX πY ⁻¹ᵁ V

omit F G in
theorem box_le_fst (U : X.Opens) (V : Y.Opens) : box πX πY U V ≤ pullback.fst πX πY ⁻¹ᵁ U := inf_le_left
omit F G in
theorem box_le_snd (U : X.Opens) (V : Y.Opens) : box πX πY U V ≤ pullback.snd πX πY ⁻¹ᵁ V := inf_le_right
omit F G in
theorem box_mono {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V) :
    box πX πY U' V' ≤ box πX πY U V :=
  inf_le_inf ((pullback.fst πX πY).preimage_mono hU) ((pullback.snd πX πY).preimage_mono hV)

abbrev NN : (pullback πX πY).Modules :=
  (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj G

omit G in

noncomputable def ρ₁ (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) :
    Γ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F, box πX πY U V) :=
  ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F).presheaf.map (homOfLE (box_le_fst πX πY U V)).op
    (pullbackLocalSection (pullback.fst πX πY) s)

omit F in

noncomputable def ρ₂ (U : X.Opens) (V : Y.Opens) (t : Γ(G, V)) :
    Γ((Scheme.Modules.pullback (pullback.snd πX πY)).obj G, box πX πY U V) :=
  ((Scheme.Modules.pullback (pullback.snd πX πY)).obj G).presheaf.map (homOfLE (box_le_snd πX πY U V)).op
    (pullbackLocalSection (pullback.snd πX πY) t)

theorem map_map {Z : Scheme.{u}} (M : Z.Modules) {U₁ U₂ U₃ : Z.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (x : Γ(M, U₃)) :
    M.presheaf.map (homOfLE h₁).op (M.presheaf.map (homOfLE h₂).op x) = M.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

omit G in
theorem map_ρ₁ {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V) (s : Γ(F, U)) :
    ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F).presheaf.map (homOfLE (box_mono πX πY hU hV)).op
        (ρ₁ πX πY F U V s) =
      ρ₁ πX πY F U' V' (F.presheaf.map (homOfLE hU).op s) := by
  rw [ρ₁, ρ₁, map_map, ← map_homOfLE_pullbackLocalSection (pullback.fst πX πY) hU s, map_map]

omit F in
theorem map_ρ₂ {U U' : X.Opens} {V V' : Y.Opens} (hU : U' ≤ U) (hV : V' ≤ V) (t : Γ(G, V)) :
    ((Scheme.Modules.pullback (pullback.snd πX πY)).obj G).presheaf.map (homOfLE (box_mono πX πY hU hV)).op
        (ρ₂ πX πY G U V t) =
      ρ₂ πX πY G U' V' (G.presheaf.map (homOfLE hV).op t) := by
  rw [ρ₂, ρ₂, map_map, ← map_homOfLE_pullbackLocalSection (pullback.snd πX πY) hV t, map_map]

omit F G in

theorem appLE_fst_algebraMap (U : X.Opens) (V : Y.Opens) (r : k) :
    (((pullback.fst πX πY).appLE U (box πX πY U V) (box_le_fst πX πY U V)).hom
        ((algebraOfHom πX U).algebraMap r) : Γ(pullback πX πY, box πX πY U V)) =
      (algebraOfHom (pullback.fst πX πY ≫ πX) (box πX πY U V)).algebraMap r := by
  rw [algebraMap_algebraOfHom, algebraMap_algebraOfHom, ← CategoryTheory.ConcreteCategory.comp_apply,
    ← CategoryTheory.ConcreteCategory.comp_apply, ← CategoryTheory.ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE]

omit F G in
theorem appLE_congr_hom {Z T : Scheme.{u}} {f g : Z ⟶ T} (h : f = g) (U : T.Opens) (V : Z.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

omit F G in

theorem appLE_snd_algebraMap (U : X.Opens) (V : Y.Opens) (r : k) :
    (((pullback.snd πX πY).appLE V (box πX πY U V) (box_le_snd πX πY U V)).hom
        ((algebraOfHom πY V).algebraMap r) : Γ(pullback πX πY, box πX πY U V)) =
      (algebraOfHom (pullback.fst πX πY ≫ πX) (box πX πY U V)).algebraMap r := by
  rw [algebraMap_algebraOfHom, algebraMap_algebraOfHom, ← CategoryTheory.ConcreteCategory.comp_apply,
    ← CategoryTheory.ConcreteCategory.comp_apply, ← CategoryTheory.ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE, appLE_congr_hom pullback.condition.symm]

def fwd₀ (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) (t : Γ(G, V)) : Γ(NN πX πY F G, box πX πY U V) :=
  tensorSections (ρ₁ πX πY F U V s) (ρ₂ πX πY G U V t)

theorem fwd₀_add_left (U : X.Opens) (V : Y.Opens) (s s' : Γ(F, U)) (t : Γ(G, V)) :
    fwd₀ πX πY F G U V (s + s') t = fwd₀ πX πY F G U V s t + fwd₀ πX πY F G U V s' t := by
  unfold fwd₀ ρ₁
  rw [pullbackLocalSection_add, map_add]
  exact tensorSections_add_left _ _ _

theorem fwd₀_add_right (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) (t t' : Γ(G, V)) :
    fwd₀ πX πY F G U V s (t + t') = fwd₀ πX πY F G U V s t + fwd₀ πX πY F G U V s t' := by
  unfold fwd₀ ρ₂
  rw [pullbackLocalSection_add, map_add]
  exact tensorSections_add_right _ _ _

theorem fwd₀_smul_left (U : X.Opens) (V : Y.Opens) (r : k) (s : Γ(F, U)) (t : Γ(G, V)) :
    fwd₀ πX πY F G U V ((algebraOfHom πX U).algebraMap r • s) t =
      (algebraOfHom (pullback.fst πX πY ≫ πX) (box πX πY U V)).algebraMap r • fwd₀ πX πY F G U V s t := by
  unfold fwd₀ ρ₁
  rw [pullbackLocalSection_smul, Scheme.Modules.map_smul, tensorSections_smul_left, ← appLE_fst_algebraMap]
  rfl

theorem fwd₀_smul_right (U : X.Opens) (V : Y.Opens) (r : k) (s : Γ(F, U)) (t : Γ(G, V)) :
    fwd₀ πX πY F G U V s ((algebraOfHom πY V).algebraMap r • t) =
      (algebraOfHom (pullback.fst πX πY ≫ πX) (box πX πY U V)).algebraMap r • fwd₀ πX πY F G U V s t := by
  unfold fwd₀ ρ₂
  rw [pullbackLocalSection_smul, Scheme.Modules.map_smul, tensorSections_smul_right, ← appLE_snd_algebraMap]
  rfl

def fwdBilin (U : X.Opens) (V : Y.Opens) :
    (ofModules πX F).obj U →ₗ[k] (ofModules πY G).obj V →ₗ[k] (ofModules (pullback.fst πX πY ≫ πX) (NN πX πY F G)).obj (box πX πY U V) :=
  LinearMap.mk₂ k (fun s t => fwd₀ πX πY F G U V s t)
    (fun s s' t => fwd₀_add_left πX πY F G U V s s' t)
    (fun r s t => fwd₀_smul_left πX πY F G U V r s t)
    (fun s t t' => fwd₀_add_right πX πY F G U V s t t')
    (fun r s t => fwd₀_smul_right πX πY F G U V r s t)

def fwd (U : X.Opens) (V : Y.Opens) :
    (ofModules πX F).obj U ⊗[k] (ofModules πY G).obj V →ₗ[k]
      (ofModules (pullback.fst πX πY ≫ πX) (NN πX πY F G)).obj (box πX πY U V) :=
  TensorProduct.lift (fwdBilin πX πY F G U V)

theorem fwd_tmul (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) (t : Γ(G, V)) :
    fwd πX πY F G U V (s ⊗ₜ t) = tensorSections (ρ₁ πX πY F U V s) (ρ₂ πX πY G U V t) :=
  rfl

theorem fwd_bijective [IsSeparated πX] [IsSeparated πY] (hF : Scheme.Modules.IsInvertible F)
    (hG : Scheme.Modules.IsInvertible G) (U : X.affineOpens) (V : Y.affineOpens) :
    Function.Bijective (fwd πX πY F G U.1 V.1) := by
  classical

  obtain ⟨hW, Φ, hΦ⟩ := Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback πX πY
    (pullback.fst πX πY) (pullback.snd πX πY) (IsPullback.of_hasPullback πX πY) U.1 U.2 V.1 V.2
  let W : (pullback πX πY).affineOpens := ⟨box πX πY U.1 V.1, hW⟩
  letI iA : Algebra Γ(X, U.1) Γ(pullback πX πY, box πX πY U.1 V.1) :=
    ((pullback.fst πX πY).appLE U.1 (box πX πY U.1 V.1) (box_le_fst πX πY U.1 V.1)).hom.toAlgebra
  letI iB : Algebra Γ(Y, V.1) Γ(pullback πX πY, box πX πY U.1 V.1) :=
    ((pullback.snd πX πY).appLE V.1 (box πX πY U.1 V.1) (box_le_snd πX πY U.1 V.1)).hom.toAlgebra
  letI := algebraOfHom πX U.1
  letI := algebraOfHom πY V.1
  letI := algebraOfHom (pullback.fst πX πY ≫ πX) (box πX πY U.1 V.1)
  haveI : IsScalarTower k Γ(X, U.1) Γ(pullback πX πY, box πX πY U.1 V.1) :=
    IsScalarTower.of_algebraMap_eq (fun r => (appLE_fst_algebraMap πX πY U.1 V.1 r).symm)
  haveI : IsScalarTower k Γ(Y, V.1) Γ(pullback πX πY, box πX πY U.1 V.1) :=
    IsScalarTower.of_algebraMap_eq (fun r => (appLE_snd_algebraMap πX πY U.1 V.1 r).symm)

  obtain ⟨β₁, hβ₁⟩ := Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback_of_le
    (pullback.fst πX πY) hF U.1 U.2 (box πX πY U.1 V.1) hW (box_le_fst πX πY U.1 V.1)
  obtain ⟨β₂, hβ₂⟩ := Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback_of_le
    (pullback.snd πX πY) hG V.1 V.2 (box πX πY U.1 V.1) hW (box_le_snd πX πY U.1 V.1)
  have hτ := Scheme.Modules.IsInvertible.bijective_lift_tensorSectionsBilin_monoidalV2
    (hF.pullback (pullback.fst πX πY)) (hG.pullback (pullback.snd πX πY)) W
  let τ := LinearEquiv.ofBijective _ hτ
  obtain ⟨g, hg⟩ := TensorProduct.exists_addEquiv_baseChange_tensor_baseChange_tmul_eq_of_bijective
    (k := k) Φ (fun a b => hΦ a b) ((ofModules πX F).obj U.1) ((ofModules πY G).obj V.1)

  let Gf : ((ofModules πX F).obj U.1 ⊗[k] (ofModules πY G).obj V.1) →+
      ((ofModules πX F).obj U.1 ⊗[k] (ofModules πY G).obj V.1) :=
    g.toAddMonoidHom.comp ((((TensorProduct.congr β₁.symm β₂.symm).toLinearMap.toAddMonoidHom.comp
      τ.symm.toLinearMap.toAddMonoidHom)).comp (fwd πX πY F G U.1 V.1).toAddMonoidHom)
  have hGf : ∀ x, Gf x = g (TensorProduct.congr β₁.symm β₂.symm (τ.symm (fwd πX πY F G U.1 V.1 x))) := fun x => rfl
  have hleft : ∀ x, g (TensorProduct.congr β₁.symm β₂.symm (τ.symm (fwd πX πY F G U.1 V.1 x))) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [← hGf]; exact Gf.map_zero
    | add x y hx hy => rw [← hGf] at hx hy ⊢; rw [Gf.map_add, hx, hy]
    | tmul s t =>
      rw [fwd_tmul]
      have h1 : τ.symm (tensorSections (ρ₁ πX πY F U.1 V.1 s) (ρ₂ πX πY G U.1 V.1 t)) =
          ρ₁ πX πY F U.1 V.1 s ⊗ₜ ρ₂ πX πY G U.1 V.1 t := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      rw [h1, TensorProduct.congr_tmul]
      have h2 : β₁.symm (ρ₁ πX πY F U.1 V.1 s) = (1 : Γ(pullback πX πY, box πX πY U.1 V.1)) ⊗ₜ s := by
        rw [LinearEquiv.symm_apply_eq]; exact (hβ₁ s).symm
      have h3 : β₂.symm (ρ₂ πX πY G U.1 V.1 t) = (1 : Γ(pullback πX πY, box πX πY U.1 V.1)) ⊗ₜ t := by
        rw [LinearEquiv.symm_apply_eq]; exact (hβ₂ t).symm
      rw [h2, h3]
      exact hg s t
  have hinj : Function.Injective (fun n => g (TensorProduct.congr β₁.symm β₂.symm (τ.symm n))) :=
    g.injective.comp ((TensorProduct.congr β₁.symm β₂.symm).injective.comp τ.symm.injective)
  constructor
  · intro x y hxy
    have h := congrArg (fun n => g (TensorProduct.congr β₁.symm β₂.symm (τ.symm n))) hxy
    simp only [hleft] at h
    exact h
  · intro n
    exact ⟨g (TensorProduct.congr β₁.symm β₂.symm (τ.symm n)), hinj (hleft _)⟩

end L4Box

open L4Box _root_.AlgebraicGeometry.OModulePresheaf _root_.AlgebraicGeometry.Scheme.Modules in
theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated πX] [IsSeparated πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G) :
    ∃ e : ∀ (U : X.affineOpens) (V : Y.affineOpens),
        (OModulePresheaf.ofModules πX F).obj U.1 ⊗[k] (OModulePresheaf.ofModules πY G).obj V.1 ≃ₗ[k]
          (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
            ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
              (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).obj
            (pullback.fst πX πY ⁻¹ᵁ U.1 ⊓ pullback.snd πX πY ⁻¹ᵁ V.1),
      ∀ (U U' : X.affineOpens) (V V' : Y.affineOpens) (hU : U'.1 ≤ U.1) (hV : V'.1 ≤ V.1)
        (s : (OModulePresheaf.ofModules πX F).obj U.1) (t : (OModulePresheaf.ofModules πY G).obj V.1),
        (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
            ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
              (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).res
          (inf_le_inf ((pullback.fst πX πY).preimage_mono hU) ((pullback.snd πX πY).preimage_mono hV))
          (e U V (s ⊗ₜ t)) =
        e U' V' ((OModulePresheaf.ofModules πX F).res hU s ⊗ₜ (OModulePresheaf.ofModules πY G).res hV t) := by
  refine ⟨fun U V => LinearEquiv.ofBijective (fwd πX πY F G U.1 V.1) (fwd_bijective πX πY F G hF hG U V), ?_⟩
  intro U U' V V' hU hV s t
  change (NN πX πY F G).presheaf.map (homOfLE (box_mono πX πY hU hV)).op
      (tensorSections (ρ₁ πX πY F U.1 V.1 s) (ρ₂ πX πY G U.1 V.1 t)) =
    fwd πX πY F G U'.1 V'.1 (F.presheaf.map (homOfLE hU).op s ⊗ₜ G.presheaf.map (homOfLE hV).op t)
  rw [fwd_tmul, map_homOfLE_tensorSections, map_ρ₁ πX πY F hU hV, map_ρ₂ πX πY G hU hV]

end
end S_AlgebraicGeometry_OModulePresheaf_exists_tensorProduct_sections_linearEquiv_sections_box_natural_of_isInvertible
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.OModulePresheaf.exists_tensorProduct_sections_linearEquiv_sections_box_natural_of_isInvertible
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated πX] [IsSeparated πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G) :
    ∃ e : ∀ (U : X.affineOpens) (V : Y.affineOpens),
        (OModulePresheaf.ofModules πX F).obj U.1 ⊗[k] (OModulePresheaf.ofModules πY G).obj V.1 ≃ₗ[k]
          (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
            ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
              (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).obj
            (pullback.fst πX πY ⁻¹ᵁ U.1 ⊓ pullback.snd πX πY ⁻¹ᵁ V.1),
      ∀ (U U' : X.affineOpens) (V V' : Y.affineOpens) (hU : U'.1 ≤ U.1) (hV : V'.1 ≤ V.1)
        (s : (OModulePresheaf.ofModules πX F).obj U.1) (t : (OModulePresheaf.ofModules πY G).obj V.1),
        (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
            ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
              (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).res
          (inf_le_inf ((pullback.fst πX πY).preimage_mono hU) ((pullback.snd πX πY).preimage_mono hV))
          (e U V (s ⊗ₜ t)) =
        e U' V' ((OModulePresheaf.ofModules πX F).res hU s ⊗ₜ (OModulePresheaf.ofModules πY G).res hV t) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_tensorProduct_sections_linearEquiv_sections_box_natural_of_isInvertible.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_strips_equiv_HTot_tensor_ofCech
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TensorProduct"

set_option maxHeartbeats 1600000

namespace L4Strip

def piUncurry (R : Type u) [CommRing R] {S T : Type u} (M : S → T → Type u) [∀ s t, AddCommGroup (M s t)]
    [∀ s t, Module R (M s t)] : (∀ s, ∀ t, M s t) ≃ₗ[R] (∀ st : S × T, M st.1 st.2) where
  toFun f st := f st.1 st.2
  invFun g s t := g (s, t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def resEquiv {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    {U U' : V.Opens} (h : U = U') : F.obj U' ≃ₗ[R] F.obj U :=
  LinearEquiv.ofLinear (F.res h.le) (F.res h.ge) (by rw [← F.res_comp]; exact F.res_refl U)
    (by rw [← F.res_comp]; exact F.res_refl U')

theorem resEquiv_apply {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
    {U U' : V.Opens} (h : U = U') (x : F.obj U') : resEquiv F h x = F.res h.le x := rfl

end L4Strip

open L4Strip _root_.AlgebraicGeometry.OModulePresheaf in
theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated πX] [IsSeparated πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (n : ℕ) :
    Nonempty (DoubleComplex.TotalComplexCohomology
        ((OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
          ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
            (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).biCech
          (𝔘.preimageFamily (pullback.fst πX πY)) (𝔙.preimageFamily (pullback.snd πX πY))) n ≃ₗ[k]
      DoubleComplex.TotalComplexCohomology
        ((ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πX F) 𝔘
            (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πX F) 𝔘)).tensor
          (ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πY G) 𝔙
            (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πY G) 𝔙))) n) := by
  classical
  obtain ⟨e2, he2⟩ :=
    OModulePresheaf.exists_tensorProduct_sections_linearEquiv_sections_box_natural_of_isInvertible πX πY F hF G hG

  let FX := OModulePresheaf.ofModules πX F
  let GY := OModulePresheaf.ofModules πY G
  let NP := OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
    ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)
  let 𝔄 := 𝔘.preimageFamily (pullback.fst πX πY)
  let 𝔅 := 𝔙.preimageFamily (pullback.snd πX πY)

  have hbox : ∀ (p q : ℕ) (s : 𝔘.Idx p) (t : 𝔙.Idx q),
      𝔄.inter s ⊓ 𝔅.inter t = pullback.fst πX πY ⁻¹ᵁ 𝔘.inter s ⊓ pullback.snd πX πY ⁻¹ᵁ 𝔙.inter t := by
    intro p q s t
    change (⨅ j, pullback.fst πX πY ⁻¹ᵁ 𝔘.U (s.1 j)) ⊓ (⨅ j, pullback.snd πX πY ⁻¹ᵁ 𝔙.U (t.1 j)) =
      pullback.fst πX πY ⁻¹ᵁ (⨅ j, 𝔘.U (s.1 j)) ⊓ pullback.snd πX πY ⁻¹ᵁ (⨅ j, 𝔙.U (t.1 j))
    rw [Scheme.OrderedAffineCover.preimage_iInf_fin, Scheme.OrderedAffineCover.preimage_iInf_fin]

  let E : ∀ (p q : ℕ) (st : 𝔘.Idx p × 𝔙.Idx q),
      (FX.obj (𝔘.inter st.1) ⊗[k] GY.obj (𝔙.inter st.2)) ≃ₗ[k] NP.obj (𝔄.inter st.1 ⊓ 𝔅.inter st.2) :=
    fun p q st => (e2 (𝔘.affineInter πX st.1) (𝔙.affineInter πY st.2)) ≪≫ₗ resEquiv NP (hbox p q st.1 st.2)
  have hE : ∀ (p q : ℕ) (st : 𝔘.Idx p × 𝔙.Idx q) (x : FX.obj (𝔘.inter st.1) ⊗[k] GY.obj (𝔙.inter st.2)),
      E p q st x = NP.res (hbox p q st.1 st.2).le (e2 (𝔘.affineInter πX st.1) (𝔙.affineInter πY st.2) x) :=
    fun p q st x => rfl

  let Φ : ∀ p q : ℕ, (FX.cochain 𝔘 p ⊗[k] GY.cochain 𝔙 q) ≃ₗ[k] OModulePresheaf.BiCech.C NP 𝔄 𝔅 p q := fun p q =>
    TensorProduct.piLeft k (GY.cochain 𝔙 q) (fun s : 𝔘.Idx p => FX.obj (𝔘.inter s)) ≪≫ₗ
      LinearEquiv.piCongrRight (fun s : 𝔘.Idx p =>
        TensorProduct.piRight k k (FX.obj (𝔘.inter s)) (fun t : 𝔙.Idx q => GY.obj (𝔙.inter t))) ≪≫ₗ
      piUncurry k (fun (s : 𝔘.Idx p) (t : 𝔙.Idx q) => FX.obj (𝔘.inter s) ⊗[k] GY.obj (𝔙.inter t)) ≪≫ₗ
      LinearEquiv.piCongrRight (fun st : 𝔘.Idx p × 𝔙.Idx q => E p q st)
  have hΦ : ∀ (p q : ℕ) (a : FX.cochain 𝔘 p) (b : GY.cochain 𝔙 q) (st : 𝔘.Idx p × 𝔙.Idx q),
      Φ p q (a ⊗ₜ b) st = E p q st (a st.1 ⊗ₜ b st.2) := by
    intro p q a b st
    simp only [Φ, LinearEquiv.trans_apply, TensorProduct.piLeft,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, TensorProduct.comm_tmul]
    rfl

  have hnatH : ∀ (p q : ℕ) (s : 𝔘.Idx (p + 1)) (t : 𝔙.Idx q) (j : Fin (p + 2))
      (a : FX.obj (𝔘.inter (𝔘.face s j))) (b : GY.obj (𝔙.inter t)),
      NP.res (BiCech.inter_inf_le_left 𝔄 𝔅 s t j) (E p q (𝔘.face s j, t) (a ⊗ₜ b)) =
        E (p + 1) q (s, t) (FX.res (𝔘.inter_le_inter_face s j) a ⊗ₜ b) := by
    intro p q s t j a b
    rw [hE, hE]
    dsimp only
    refine (OModulePresheaf.res_res NP _ _ _).trans ?_
    conv_rhs => rw [← GY.res_refl_apply (𝔙.inter t) b]
    rw [← he2 (𝔘.affineInter πX (𝔘.face s j)) (𝔘.affineInter πX s) (𝔙.affineInter πY t) (𝔙.affineInter πY t)
        (𝔘.inter_le_inter_face s j) le_rfl a b]
    exact (OModulePresheaf.res_res NP _ _ _).symm
  have hnatV : ∀ (p q : ℕ) (s : 𝔘.Idx p) (t : 𝔙.Idx (q + 1)) (j : Fin (q + 2))
      (a : FX.obj (𝔘.inter s)) (b : GY.obj (𝔙.inter (𝔙.face t j))),
      NP.res (BiCech.inter_inf_le_right 𝔄 𝔅 s t j) (E p q (s, 𝔙.face t j) (a ⊗ₜ b)) =
        E p (q + 1) (s, t) (a ⊗ₜ GY.res (𝔙.inter_le_inter_face t j) b) := by
    intro p q s t j a b
    rw [hE, hE]
    dsimp only
    refine (OModulePresheaf.res_res NP _ _ _).trans ?_
    conv_rhs => rw [← FX.res_refl_apply (𝔘.inter s) a]
    rw [← he2 (𝔘.affineInter πX s) (𝔘.affineInter πX s) (𝔙.affineInter πY (𝔙.face t j)) (𝔙.affineInter πY t)
        le_rfl (𝔙.inter_le_inter_face t j) a b]
    exact (OModulePresheaf.res_res NP _ _ _).symm

  have hcomH : ∀ (p q : ℕ) (y : FX.cochain 𝔘 p ⊗[k] GY.cochain 𝔙 q),
      BiCech.dH NP 𝔄 𝔅 p q (Φ p q y) = Φ (p + 1) q ((FX.d 𝔘 p).rTensor (GY.cochain 𝔙 q) y) := by
    intro p q
    suffices h : (BiCech.dH NP 𝔄 𝔅 p q) ∘ₗ (Φ p q).toLinearMap =
        (Φ (p + 1) q).toLinearMap ∘ₗ (FX.d 𝔘 p).rTensor (GY.cochain 𝔙 q) from
      fun y => congrFun (congrArg DFunLike.coe h) y
    refine TensorProduct.ext' fun a b => ?_
    change BiCech.dH NP 𝔄 𝔅 p q (Φ p q (a ⊗ₜ b)) = Φ (p + 1) q ((FX.d 𝔘 p).rTensor (GY.cochain 𝔙 q) (a ⊗ₜ b))
    rw [LinearMap.rTensor_tmul]
    funext st
    obtain ⟨s, t⟩ := st
    rw [BiCech.horizontalDifferential_apply, hΦ]
    change _ = E (p + 1) q (s, t) ((FX.d 𝔘 p a s) ⊗ₜ b t)
    rw [OModulePresheaf.d_apply]
    let ℓ : FX.obj (𝔘.inter s) →ₗ[k] NP.obj (𝔄.inter s ⊓ 𝔅.inter t) :=
      (E (p + 1) q (s, t)).toLinearMap ∘ₗ ((TensorProduct.mk k (FX.obj (𝔘.inter s)) (GY.obj (𝔙.inter t))).flip (b t))
    have hℓ : ∀ m, ℓ m = E (p + 1) q (s, t) (m ⊗ₜ b t) := fun m => rfl
    rw [← hℓ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hℓ, hΦ]
    exact congrArg _ (hnatH p q s t j (a (𝔘.face s j)) (b t))

  have hcomV : ∀ (p q : ℕ) (y : FX.cochain 𝔘 p ⊗[k] GY.cochain 𝔙 q),
      BiCech.dV NP 𝔄 𝔅 p q (Φ p q y) = Φ p (q + 1) ((GY.d 𝔙 q).lTensor (FX.cochain 𝔘 p) y) := by
    intro p q
    suffices h : (BiCech.dV NP 𝔄 𝔅 p q) ∘ₗ (Φ p q).toLinearMap =
        (Φ p (q + 1)).toLinearMap ∘ₗ (GY.d 𝔙 q).lTensor (FX.cochain 𝔘 p) from
      fun y => congrFun (congrArg DFunLike.coe h) y
    refine TensorProduct.ext' fun a b => ?_
    change BiCech.dV NP 𝔄 𝔅 p q (Φ p q (a ⊗ₜ b)) = Φ p (q + 1) ((GY.d 𝔙 q).lTensor (FX.cochain 𝔘 p) (a ⊗ₜ b))
    rw [LinearMap.lTensor_tmul]
    funext st
    obtain ⟨s, t⟩ := st
    rw [BiCech.verticalDifferential_apply, hΦ]
    change _ = E p (q + 1) (s, t) (a s ⊗ₜ (GY.d 𝔙 q b t))
    rw [OModulePresheaf.d_apply]
    let ℓ : GY.obj (𝔙.inter t) →ₗ[k] NP.obj (𝔄.inter s ⊓ 𝔅.inter t) :=
      (E p (q + 1) (s, t)).toLinearMap ∘ₗ (TensorProduct.mk k (FX.obj (𝔘.inter s)) (GY.obj (𝔙.inter t)) (a s))
    have hℓ : ∀ m, ℓ m = E p (q + 1) (s, t) (a s ⊗ₜ m) := fun m => rfl
    rw [← hℓ, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hℓ, hΦ]
    exact congrArg _ (hnatV p q s t j (a s) (b (𝔙.face t j)))

  refine DoubleComplex.nonempty_totalCohomology_equiv_of_levelwise_equiv _ _ (fun p q => (Φ p q).symm) ?_ ?_ n
  · intro p q x
    obtain ⟨y, rfl⟩ : ∃ y, x = Φ p q y := ⟨(Φ p q).symm x, ((Φ p q).apply_symm_apply x).symm⟩
    change (Φ (p + 1) q).symm (BiCech.dH NP 𝔄 𝔅 p q (Φ p q y)) =
      (FX.d 𝔘 p).rTensor (GY.cochain 𝔙 q) ((Φ p q).symm (Φ p q y))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact hcomH p q y
  · intro p q x
    obtain ⟨y, rfl⟩ : ∃ y, x = Φ p q y := ⟨(Φ p q).symm x, ((Φ p q).apply_symm_apply x).symm⟩
    change (Φ p (q + 1)).symm (BiCech.dV NP 𝔄 𝔅 p q (Φ p q y)) =
      (GY.d 𝔙 q).lTensor (FX.cochain 𝔘 p) ((Φ p q).symm (Φ p q y))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact hcomV p q y
end S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_strips_equiv_HTot_tensor_ofCech
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_HTot_biCech_strips_equiv_HTot_tensor_ofCech
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated πX] [IsSeparated πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (n : ℕ) :
    Nonempty (DoubleComplex.TotalComplexCohomology
        ((OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
          ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
            (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).biCech
          (𝔘.preimageFamily (pullback.fst πX πY)) (𝔙.preimageFamily (pullback.snd πX πY))) n ≃ₗ[k]
      DoubleComplex.TotalComplexCohomology
        ((ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πX F) 𝔘
            (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πX F) 𝔘)).tensor
          (ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πY G) 𝔙
            (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πY G) 𝔙))) n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_strips_equiv_HTot_tensor_ofCech.solution
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.nonempty_HTot_equiv_prod_of_levelwise_equiv_prod
    {R : Type u} [CommRing R] (S A B : DoubleComplex.Bounded R)
    (e : ∀ p q : ℕ, S.C p q ≃ₗ[R] (A.C p q × B.C p q))
    (hH : ∀ (p q : ℕ) (x : S.C p q), e (p + 1) q (S.dH p q x) = (A.dH p q (e p q x).1, B.dH p q (e p q x).2))
    (hV : ∀ (p q : ℕ) (x : S.C p q), e p (q + 1) (S.dV p q x) = (A.dV p q (e p q x).1, B.dV p q (e p q x).2))
    (n : ℕ) :
    Nonempty (DoubleComplex.TotalComplexCohomology S n ≃ₗ[R] (DoubleComplex.TotalComplexCohomology A n × DoubleComplex.TotalComplexCohomology B n)) := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_nonempty_HTot_equiv_prod_of_levelwise_equiv_prod.solution
end
section
namespace FermatProofs.S_DoubleComplex_subsingleton_HTot_of_rowContraction

set_option autoImplicit false

universe u

namespace RowContraction

open DoubleComplex

set_option maxHeartbeats 3200000 in
theorem main
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C (p + 1) q →ₗ[R] T.C p q)
    (h0 : ∀ (q : ℕ) (x : T.C 0 q), s 0 q (T.dH 0 q x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C (p + 1) q), s (p + 1) q (T.dH (p + 1) q x) + T.dH p q (s p q x) = x)
    (hsV : ∀ (p q : ℕ) (x : T.C (p + 1) q), s p (q + 1) (T.dV (p + 1) q x) = T.dV p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) := by
  classical
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := c
  have hc' : ∀ i : Diag (n + 1), dTot T n c i = 0 := fun i => by rw [LinearMap.mem_ker.mp hc]; rfl
  cases n with
  | zero =>

    change (⟨c, hc⟩ : LinearMap.ker (dTot T 0)) ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    obtain ⟨⟨p, q⟩, h⟩ := i
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    have h1 : T.dH 0 0 (c ⟨(0, 0), h⟩) = 0 := by
      have := hc' ⟨(1, 0), by omega⟩
      rw [dTot_apply_succ_zero] at this
      exact this
    change c ⟨(0, 0), h⟩ = 0
    rw [← h0 0 (c ⟨(0, 0), h⟩), h1, map_zero]
  | succ m =>

    change (⟨c, hc⟩ : LinearMap.ker (dTot T (m + 1))) ∈ (LinearMap.range (dTot T m)).comap (LinearMap.ker (dTot T (m + 1))).subtype
    rw [Submodule.mem_comap, LinearMap.mem_range]
    let b : Tot T m := fun i => s i.1.1 i.1.2 (c ⟨(i.1.1 + 1, i.1.2), by have := i.2; omega⟩)
    refine ⟨b, ?_⟩
    change dTot T m b = c
    funext i
    obtain ⟨⟨pp, q⟩, h⟩ := i
    match pp, q, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, q' + 1, h =>
      rw [dTot_apply_zero_succ]
      change T.dV 0 q' (s 0 q' (c ⟨(1, q'), by omega⟩)) = c ⟨(0, q' + 1), h⟩
      have hcoc := hc' ⟨(1, q' + 1), by omega⟩
      rw [dTot_apply_succ_succ, pow_one, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at hcoc

      rw [← hsV 0 q', ← h0 (q' + 1) (c ⟨(0, q' + 1), h⟩)]
      congr 1
      convert hcoc.symm using 2
    | p' + 1, 0, h =>
      rw [dTot_apply_succ_zero]
      change T.dH p' 0 (s p' 0 (c ⟨(p' + 1, 0), by omega⟩)) = c ⟨(p' + 1, 0), h⟩
      have hcoc := hc' ⟨(p' + 2, 0), by omega⟩
      rw [dTot_apply_succ_zero] at hcoc

      have := hs p' 0 (c ⟨(p' + 1, 0), h⟩)
      have e1 : c ⟨(p' + 1, 0), (by omega : p' + 1 + 0 = m + 1)⟩ = c ⟨(p' + 1, 0), h⟩ := rfl
      rw [e1] at hcoc
      rw [hcoc, map_zero, zero_add] at this
      exact this
    | p' + 1, q' + 1, h =>
      rw [dTot_apply_succ_succ]
      change T.dH p' (q' + 1) (s p' (q' + 1) (c ⟨(p' + 1, q' + 1), by omega⟩)) +
          ((-1 : ℤ) ^ (p' + 1)) • T.dV (p' + 1) q' (s (p' + 1) q' (c ⟨(p' + 2, q'), by omega⟩)) =
        c ⟨(p' + 1, q' + 1), h⟩
      have hcoc := hc' ⟨(p' + 2, q' + 1), by omega⟩
      rw [dTot_apply_succ_succ] at hcoc

      have hsplit := hs p' (q' + 1) (c ⟨(p' + 1, q' + 1), h⟩)
      have e1 : c ⟨(p' + 1, q' + 1), (by omega : p' + 1 + (q' + 1) = m + 1)⟩ = c ⟨(p' + 1, q' + 1), h⟩ := rfl
      rw [e1] at hcoc
      have hdh : T.dH (p' + 1) (q' + 1) (c ⟨(p' + 1, q' + 1), h⟩) =
          -(((-1 : ℤ) ^ (p' + 2)) • T.dV (p' + 2) q' (c ⟨(p' + 2, q'), by omega⟩)) := eq_neg_of_add_eq_zero_left hcoc
      have key : T.dH p' (q' + 1) (s p' (q' + 1) (c ⟨(p' + 1, q' + 1), h⟩)) =
          c ⟨(p' + 1, q' + 1), h⟩ + ((-1 : ℤ) ^ (p' + 2)) • T.dV (p' + 1) q' (s (p' + 1) q' (c ⟨(p' + 2, q'), by omega⟩)) := by
        have := hsplit
        rw [hdh, map_neg, map_zsmul, hsV, neg_add_eq_iff_eq_add] at this
        rw [this]; exact add_comm _ _
      rw [key, add_assoc, ← add_smul, show ((-1 : ℤ) ^ (p' + 2) + (-1) ^ (p' + 1)) = 0 from by ring, zero_smul, add_zero]

end RowContraction

theorem solution
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C (p + 1) q →ₗ[R] T.C p q)
    (h0 : ∀ (q : ℕ) (x : T.C 0 q), s 0 q (T.dH 0 q x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C (p + 1) q), s (p + 1) q (T.dH (p + 1) q x) + T.dH p q (s p q x) = x)
    (hsV : ∀ (p q : ℕ) (x : T.C (p + 1) q), s p (q + 1) (T.dV (p + 1) q x) = T.dV p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) :=
  RowContraction.main T s h0 hs hsV n
end S_DoubleComplex_subsingleton_HTot_of_rowContraction
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.subsingleton_HTot_of_rowContraction
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C (p + 1) q →ₗ[R] T.C p q)
    (h0 : ∀ (q : ℕ) (x : T.C 0 q), s 0 q (T.dH 0 q x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C (p + 1) q), s (p + 1) q (T.dH (p + 1) q x) + T.dH p q (s p q x) = x)
    (hsV : ∀ (p q : ℕ) (x : T.C (p + 1) q), s p (q + 1) (T.dV (p + 1) q x) = T.dV p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_subsingleton_HTot_of_rowContraction.solution
end
section
namespace FermatProofs.S_DoubleComplex_subsingleton_HTot_of_colContraction

set_option autoImplicit false

universe u

namespace ColContraction

open DoubleComplex

set_option maxHeartbeats 3200000 in
theorem main
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C p (q + 1) →ₗ[R] T.C p q)
    (h0 : ∀ (p : ℕ) (x : T.C p 0), s p 0 (T.dV p 0 x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C p (q + 1)), s p (q + 1) (T.dV p (q + 1) x) + T.dV p q (s p q x) = x)
    (hsH : ∀ (p q : ℕ) (x : T.C p (q + 1)), s (p + 1) q (T.dH p (q + 1) x) = T.dH p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) := by
  classical
  have hsq : ∀ p' : ℕ, ((-1 : ℤ) ^ p') * (-1) ^ p' = 1 := fun p' => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := c
  have hc' : ∀ i : Diag (n + 1), dTot T n c i = 0 := fun i => by rw [LinearMap.mem_ker.mp hc]; rfl
  cases n with
  | zero =>
    change (⟨c, hc⟩ : LinearMap.ker (dTot T 0)) ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i
    obtain ⟨⟨p, q⟩, h⟩ := i
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    have h1 : T.dV 0 0 (c ⟨(0, 0), h⟩) = 0 := by
      have := hc' ⟨(0, 1), by omega⟩
      rw [dTot_apply_zero_succ] at this
      exact this
    change c ⟨(0, 0), h⟩ = 0
    rw [← h0 0 (c ⟨(0, 0), h⟩), h1, map_zero]
  | succ m =>
    change (⟨c, hc⟩ : LinearMap.ker (dTot T (m + 1))) ∈ (LinearMap.range (dTot T m)).comap (LinearMap.ker (dTot T (m + 1))).subtype
    rw [Submodule.mem_comap, LinearMap.mem_range]
    let b : Tot T m := fun i => ((-1 : ℤ) ^ i.1.1) • s i.1.1 i.1.2 (c ⟨(i.1.1, i.1.2 + 1), by have := i.2; omega⟩)
    refine ⟨b, ?_⟩
    change dTot T m b = c
    funext i
    obtain ⟨⟨pp, q⟩, h⟩ := i
    match pp, q, h with
    | 0, 0, h => exact absurd h (by omega)
    | 0, q' + 1, h =>
      rw [dTot_apply_zero_succ]
      change T.dV 0 q' (((-1 : ℤ) ^ 0) • s 0 q' (c ⟨(0, q' + 1), by omega⟩)) = c ⟨(0, q' + 1), h⟩
      rw [pow_zero, one_smul]
      have hcoc := hc' ⟨(0, q' + 2), by omega⟩
      rw [dTot_apply_zero_succ] at hcoc
      have e1 : c ⟨(0, q' + 1), (by omega : 0 + (q' + 1) = m + 1)⟩ = c ⟨(0, q' + 1), h⟩ := rfl
      rw [e1] at hcoc
      have := hs 0 q' (c ⟨(0, q' + 1), h⟩)
      rw [hcoc, map_zero, zero_add] at this
      exact this
    | p' + 1, 0, h =>
      rw [dTot_apply_succ_zero]
      change T.dH p' 0 (((-1 : ℤ) ^ p') • s p' 0 (c ⟨(p', 1), by omega⟩)) = c ⟨(p' + 1, 0), h⟩
      have hcoc := hc' ⟨(p' + 1, 1), by omega⟩
      rw [dTot_apply_succ_succ] at hcoc

      have e1 : c ⟨(p' + 1, 0), (by omega : p' + 1 + 0 = m + 1)⟩ = c ⟨(p' + 1, 0), h⟩ := rfl
      rw [e1] at hcoc
      have hdh : T.dH p' 1 (c ⟨(p', 1), by omega⟩) = ((-1 : ℤ) ^ p') • T.dV (p' + 1) 0 (c ⟨(p' + 1, 0), h⟩) := by
        have := eq_neg_of_add_eq_zero_left hcoc
        rw [this, ← neg_smul, pow_succ]
        congr 1; ring
      rw [map_zsmul, ← hsH, hdh, map_zsmul, smul_smul, hsq, one_smul, h0]
    | p' + 1, q' + 1, h =>
      rw [dTot_apply_succ_succ]
      change T.dH p' (q' + 1) (((-1 : ℤ) ^ p') • s p' (q' + 1) (c ⟨(p', q' + 2), by omega⟩)) +
          ((-1 : ℤ) ^ (p' + 1)) • T.dV (p' + 1) q' (((-1 : ℤ) ^ (p' + 1)) • s (p' + 1) q' (c ⟨(p' + 1, q' + 1), by omega⟩)) =
        c ⟨(p' + 1, q' + 1), h⟩
      have hcoc := hc' ⟨(p' + 1, q' + 2), by omega⟩
      rw [dTot_apply_succ_succ] at hcoc

      have e1 : c ⟨(p' + 1, q' + 1), (by omega : p' + 1 + (q' + 1) = m + 1)⟩ = c ⟨(p' + 1, q' + 1), h⟩ := rfl
      rw [e1] at hcoc
      have hdh : T.dH p' (q' + 2) (c ⟨(p', q' + 2), by omega⟩) =
          ((-1 : ℤ) ^ p') • T.dV (p' + 1) (q' + 1) (c ⟨(p' + 1, q' + 1), h⟩) := by
        have := eq_neg_of_add_eq_zero_left hcoc
        rw [this, ← neg_smul, pow_succ]
        congr 1; ring
      rw [map_zsmul, ← hsH, hdh, map_zsmul, smul_smul, hsq, one_smul, map_zsmul, smul_smul, hsq, one_smul]
      exact hs (p' + 1) q' (c ⟨(p' + 1, q' + 1), h⟩)

end ColContraction

theorem solution
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C p (q + 1) →ₗ[R] T.C p q)
    (h0 : ∀ (p : ℕ) (x : T.C p 0), s p 0 (T.dV p 0 x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C p (q + 1)), s p (q + 1) (T.dV p (q + 1) x) + T.dV p q (s p q x) = x)
    (hsH : ∀ (p q : ℕ) (x : T.C p (q + 1)), s (p + 1) q (T.dH p (q + 1) x) = T.dH p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) :=
  ColContraction.main T s h0 hs hsH n
end S_DoubleComplex_subsingleton_HTot_of_colContraction
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem DoubleComplex.subsingleton_HTot_of_colContraction
    {R : Type u} [CommRing R] (T : DoubleComplex.Bounded R)
    (s : ∀ p q : ℕ, T.C p (q + 1) →ₗ[R] T.C p q)
    (h0 : ∀ (p : ℕ) (x : T.C p 0), s p 0 (T.dV p 0 x) = x)
    (hs : ∀ (p q : ℕ) (x : T.C p (q + 1)), s p (q + 1) (T.dV p (q + 1) x) + T.dV p q (s p q x) = x)
    (hsH : ∀ (p q : ℕ) (x : T.C p (q + 1)), s (p + 1) q (T.dH p (q + 1) x) = T.dH p q (s p q x))
    (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology T n) := by p2m_exact_reverting @_root_.FermatProofs.S_DoubleComplex_subsingleton_HTot_of_colContraction.solution
end
section
namespace FermatProofs.S_CochainCx_Bounded_exists_contractible_levelwise_equiv_prod

set_option autoImplicit false

universe u

noncomputable section

namespace ModuleCochainComplex
p2m_export "ModuleCochainComplex" "Bounded Bounded.B_zero Bounded.B_succ"
namespace Bounded
p2m_export "ModuleCochainComplex.Bounded" "B H B_zero B_succ d X N d_sq hBound"
p2m_open "ModuleCochainComplex.Bounded ModuleCochainComplex"

namespace BoundedComplexSplitting

variable {k : Type u} [Field k] (C : ModuleCochainComplex.Bounded k)

abbrev Z (p : ℕ) : Submodule k (C.X p) := LinearMap.ker (C.d p)

noncomputable def W (p : ℕ) : Submodule k (C.X p) := (Submodule.exists_isCompl (Z C p)).choose

theorem isCompl_Z_W (p : ℕ) : IsCompl (Z C p) (W C p) := (Submodule.exists_isCompl (Z C p)).choose_spec

noncomputable def Hc (p : ℕ) : Submodule k (Z C p) := (Submodule.exists_isCompl (C.B p)).choose

theorem isCompl_B_Hc (p : ℕ) : IsCompl (C.B p) (Hc C p) := (Submodule.exists_isCompl (C.B p)).choose_spec

def Bx (p : ℕ) : Submodule k (C.X p) := (C.B p).map (Z C p).subtype

theorem d_mem_Z (p : ℕ) (x : C.X p) : C.d p x ∈ Z C (p + 1) := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, C.d_sq, LinearMap.zero_apply]

theorem d_mem_B (p : ℕ) (x : C.X p) : (⟨C.d p x, d_mem_Z C p x⟩ : Z C (p + 1)) ∈ C.B (p + 1) := by
  rw [ModuleCochainComplex.Bounded.B_succ, Submodule.mem_comap]
  exact ⟨x, rfl⟩

theorem differential_mem_boundaries₂ (p : ℕ) (x : C.X p) : C.d p x ∈ Bx C (p + 1) := by
  rw [Bx, Submodule.mem_map]
  exact ⟨⟨C.d p x, d_mem_Z C p x⟩, d_mem_B C p x, rfl⟩

theorem Bx_zero : Bx C 0 = ⊥ := by
  rw [Bx, ModuleCochainComplex.Bounded.B_zero, Submodule.map_bot]

noncomputable def cyclesProdComplementEquiv (p : ℕ) : (Z C p × W C p) ≃ₗ[k] C.X p :=
  Submodule.prodEquivOfIsCompl (Z C p) (W C p) (isCompl_Z_W C p)

noncomputable def boundariesProdComplementEquivCycles (p : ℕ) : (C.B p × Hc C p) ≃ₗ[k] Z C p :=
  Submodule.prodEquivOfIsCompl (C.B p) (Hc C p) (isCompl_B_Hc C p)

noncomputable def qH (p : ℕ) : C.H p ≃ₗ[k] Hc C p :=
  Submodule.quotientEquivOfIsCompl (C.B p) (Hc C p) (isCompl_B_Hc C p)

noncomputable def iB (p : ℕ) : C.B p ≃ₗ[k] Bx C p :=
  Submodule.equivMapOfInjective (Z C p).subtype (Z C p).injective_subtype (C.B p)

theorem coe_iB_eq_coe (p : ℕ) (b : C.B p) : ((iB C p b : Bx C p) : C.X p) = ((b : Z C p) : C.X p) :=
  Submodule.coe_equivMapOfInjective_apply (Z C p).subtype (Z C p).injective_subtype (C.B p) b

theorem decomp (p : ℕ) (x : C.X p) :
    x = (((cyclesProdComplementEquiv C p).symm x).1 : C.X p) + (((cyclesProdComplementEquiv C p).symm x).2 : C.X p) := by
  conv_lhs => rw [← (cyclesProdComplementEquiv C p).apply_symm_apply x]
  exact Submodule.coe_prodEquivOfIsCompl' _ _ _ _

theorem d_eq_d_snd (p : ℕ) (x : C.X p) :
    C.d p x = C.d p (((cyclesProdComplementEquiv C p).symm x).2 : C.X p) := by
  conv_lhs => rw [decomp C p x]
  rw [map_add, LinearMap.mem_ker.1 ((cyclesProdComplementEquiv C p).symm x).1.2, zero_add]

def dW0 (p : ℕ) : W C p →ₗ[k] Bx C (p + 1) :=
  LinearMap.codRestrict (Bx C (p + 1)) (C.d p ∘ₗ (W C p).subtype) (fun w => differential_mem_boundaries₂ C p w)

theorem dW0_coe (p : ℕ) (w : W C p) : ((dW0 C p w : Bx C (p + 1)) : C.X (p + 1)) = C.d p w := rfl

theorem dW0_injective (p : ℕ) : Function.Injective (dW0 C p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have h1 : (w : C.X p) ∈ Z C p := by
    rw [LinearMap.mem_ker, ← dW0_coe, hw]; rfl
  have h2 : (w : C.X p) = 0 := Submodule.disjoint_def.1 (isCompl_Z_W C p).disjoint _ h1 w.2
  exact Subtype.ext h2

theorem dW0_surjective (p : ℕ) : Function.Surjective (dW0 C p) := by
  intro y
  obtain ⟨z, hz, hzy⟩ := (Submodule.mem_map.1 y.2)
  rw [ModuleCochainComplex.Bounded.B_succ, Submodule.mem_comap, LinearMap.mem_range] at hz
  obtain ⟨x, hx⟩ := hz
  refine ⟨((cyclesProdComplementEquiv C p).symm x).2, Subtype.ext ?_⟩
  rw [dW0_coe, ← d_eq_d_snd, hx, ← hzy]

noncomputable def φ (p : ℕ) : W C p ≃ₗ[k] Bx C (p + 1) :=
  LinearEquiv.ofBijective (dW0 C p) ⟨dW0_injective C p, dW0_surjective C p⟩

theorem φ_coe (p : ℕ) (w : W C p) : ((φ C p w : Bx C (p + 1)) : C.X (p + 1)) = C.d p w := rfl

theorem subsingleton_submodule {M : Type u} [AddCommGroup M] [Module k M] [Subsingleton M]
    (S : Submodule k M) : Subsingleton S :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩

noncomputable def E : ModuleCochainComplex.Bounded k where
  X p := Bx C p × W C p
  d p := LinearMap.inl k (Bx C (p + 1)) (W C (p + 1)) ∘ₗ (φ C p).toLinearMap ∘ₗ
    LinearMap.snd k (Bx C p) (W C p)
  d_sq p := by
    ext x <;> simp
  N := C.N
  hBound n hn := by
    haveI := C.hBound n hn
    haveI := subsingleton_submodule (k := k) (Bx C n)
    haveI := subsingleton_submodule (k := k) (W C n)
    infer_instance

theorem E_d_apply (p : ℕ) (x : Bx C p × W C p) :
    (E C).d p x = ((φ C p x.2 : Bx C (p + 1)), (0 : W C (p + 1))) := rfl

noncomputable def σ (p : ℕ) : (E C).X (p + 1) →ₗ[k] (E C).X p :=
  LinearMap.inr k (Bx C p) (W C p) ∘ₗ (φ C p).symm.toLinearMap ∘ₗ LinearMap.fst k (Bx C (p + 1)) (W C (p + 1))

theorem σ_apply (p : ℕ) (x : Bx C (p + 1) × W C (p + 1)) :
    σ C p x = ((0 : Bx C p), (φ C p).symm x.1) := rfl

theorem σ_d_zero (x : (E C).X 0) : σ C 0 ((E C).d 0 x) = x := by
  obtain ⟨b, w⟩ := x
  rw [E_d_apply, σ_apply]
  refine Prod.ext ?_ ?_
  · have hb : (b : C.X 0) ∈ (⊥ : Submodule k (C.X 0)) := by rw [← Bx_zero C]; exact b.2
    rw [Submodule.mem_bot] at hb
    exact (Subtype.ext hb.symm : (0 : Bx C 0) = b)
  · exact (φ C 0).symm_apply_apply w

theorem σ_d_succ (p : ℕ) (x : (E C).X (p + 1)) :
    σ C (p + 1) ((E C).d (p + 1) x) + (E C).d p (σ C p x) = x := by
  obtain ⟨b, w⟩ := x
  rw [E_d_apply, σ_apply, σ_apply, E_d_apply]
  refine Prod.ext ?_ ?_
  · show (0 : Bx C (p + 1)) + φ C p ((φ C p).symm b) = b
    rw [LinearEquiv.apply_symm_apply, zero_add]
  · show (φ C (p + 1)).symm (φ C (p + 1) w) + 0 = w
    rw [LinearEquiv.symm_apply_apply, add_zero]

noncomputable def e (p : ℕ) : C.X p ≃ₗ[k] (C.H p × (E C).X p) :=
  (cyclesProdComplementEquiv C p).symm.trans <|
    (((boundariesProdComplementEquivCycles C p).symm.prodCongr (LinearEquiv.refl k (W C p))).trans <|
      (((LinearEquiv.prodComm k (C.B p) (Hc C p)).prodCongr (LinearEquiv.refl k (W C p))).trans <|
        ((LinearEquiv.prodAssoc k (Hc C p) (C.B p) (W C p)).trans <|
          ((qH C p).symm.prodCongr ((iB C p).prodCongr (LinearEquiv.refl k (W C p)))))))

theorem e_apply (p : ℕ) (x : C.X p) :
    e C p x = ((qH C p).symm ((boundariesProdComplementEquivCycles C p).symm ((cyclesProdComplementEquiv C p).symm x).1).2,
      (iB C p ((boundariesProdComplementEquivCycles C p).symm ((cyclesProdComplementEquiv C p).symm x).1).1, ((cyclesProdComplementEquiv C p).symm x).2)) := rfl

theorem e_d (p : ℕ) (x : C.X p) : e C (p + 1) (C.d p x) = (0, (E C).d p (e C p x).2) := by
  have hyZ := d_mem_Z C p x
  have hyB := d_mem_B C p x
  have h1 : (cyclesProdComplementEquiv C (p + 1)).symm (C.d p x) = (⟨C.d p x, hyZ⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ _ ⟨C.d p x, hyZ⟩
  have h2 : (boundariesProdComplementEquivCycles C (p + 1)).symm ⟨C.d p x, hyZ⟩ = (⟨⟨C.d p x, hyZ⟩, hyB⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left (C.B (p + 1)) (Hc C (p + 1)) (isCompl_B_Hc C (p + 1))
      ⟨⟨C.d p x, hyZ⟩, hyB⟩
  rw [e_apply, h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [map_zero, e_apply]
  dsimp only
  rw [E_d_apply]
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  dsimp only
  rw [coe_iB_eq_coe, φ_coe, ← d_eq_d_snd]

end BoundedComplexSplitting

end ModuleCochainComplex.Bounded

end

open ModuleCochainComplex.Bounded.BoundedComplexSplitting in
theorem solution
    {k : Type u} [Field k] (C : ModuleCochainComplex.Bounded k) :
    ∃ (E : ModuleCochainComplex.Bounded k) (σ : ∀ p : ℕ, E.X (p + 1) →ₗ[k] E.X p)
      (_ : ∀ x : E.X 0, σ 0 (E.d 0 x) = x)
      (_ : ∀ (p : ℕ) (x : E.X (p + 1)), σ (p + 1) (E.d (p + 1) x) + E.d p (σ p x) = x)
      (e : ∀ p : ℕ, C.X p ≃ₗ[k] (C.H p × E.X p)),
      ∀ (p : ℕ) (x : C.X p), e (p + 1) (C.d p x) = (0, E.d p (e p x).2) := by
  exact ⟨E C, σ C, σ_d_zero C, σ_d_succ C, e C, e_d C⟩
end S_CochainCx_Bounded_exists_contractible_levelwise_equiv_prod
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem ModuleCochainComplex.Bounded.exists_contractible_levelwise_equiv_prod
    {k : Type u} [Field k] (C : ModuleCochainComplex.Bounded k) :
    ∃ (E : ModuleCochainComplex.Bounded k) (σ : ∀ p : ℕ, E.X (p + 1) →ₗ[k] E.X p)
      (_ : ∀ x : E.X 0, σ 0 (E.d 0 x) = x)
      (_ : ∀ (p : ℕ) (x : E.X (p + 1)), σ (p + 1) (E.d (p + 1) x) + E.d p (σ p x) = x)
      (e : ∀ p : ℕ, C.X p ≃ₗ[k] (C.H p × E.X p)),
      ∀ (p : ℕ) (x : C.X p), e (p + 1) (C.d p x) = (0, E.d p (e p x).2) := by p2m_exact_reverting @_root_.FermatProofs.S_CochainCx_Bounded_exists_contractible_levelwise_equiv_prod.solution
end
section
namespace FermatProofs.S_CochainCx_Bounded_finrank_HTot_tensor_eq_sum_mul

set_option autoImplicit false

universe u

open TensorProduct

namespace AlgKunneth

open DoubleComplex ModuleCochainComplex

variable {k : Type u} [Field k]

def prodDoubleComplex (A B : DoubleComplex.Bounded k) : DoubleComplex.Bounded k where
  C p q := A.C p q × B.C p q
  dH p q := (A.dH p q).prodMap (B.dH p q)
  dV p q := (A.dV p q).prodMap (B.dV p q)
  horizontalDifferential_sq p q := by
    rw [LinearMap.prodMap_comp, A.horizontalDifferential_sq, B.horizontalDifferential_sq, LinearMap.prodMap_zero]
  verticalDifferential_sq p q := by
    rw [LinearMap.prodMap_comp, A.verticalDifferential_sq, B.verticalDifferential_sq, LinearMap.prodMap_zero]
  dHV_comm p q := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply]
    exact Prod.ext (LinearMap.congr_fun (A.dHV_comm p q) a) (LinearMap.congr_fun (B.dHV_comm p q) b)
  N := max A.N B.N
  hBound p q h := by
    have hA : Subsingleton (A.C p q) := A.hBound p q (h.imp le_of_max_le_left le_of_max_le_left)
    have hB : Subsingleton (B.C p q) := B.hBound p q (h.imp le_of_max_le_right le_of_max_le_right)
    infer_instance

def zeroDifferentialComplex (V : ℕ → Type u) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)] (N : ℕ)
    (hV : ∀ n, N ≤ n → Subsingleton (V n)) : ModuleCochainComplex.Bounded k where
  X := V
  d _ := 0
  d_sq _ := by simp
  N := N
  hBound := hV

theorem subsingleton_H (C : ModuleCochainComplex.Bounded k) (n : ℕ) (hn : C.N ≤ n) : Subsingleton (C.H n) := by
  haveI := C.hBound n hn
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [show y = 0 from Subsingleton.elim _ _, Submodule.Quotient.mk_zero]

def HCx (C : ModuleCochainComplex.Bounded k) : ModuleCochainComplex.Bounded k :=
  zeroDifferentialComplex (fun p => C.H p) C.N (fun n hn => subsingleton_H C n hn)

scoped instance fintypeDiag (n : ℕ) : Fintype (Diag n) :=
  Fintype.ofEquiv (Fin (n + 1))
    { toFun := fun j => ⟨(j.1, n - j.1), by have := j.2; simp; omega⟩
      invFun := fun i => ⟨i.1.1, by have := i.2; omega⟩
      left_inv := fun j => by ext; rfl
      right_inv := fun i => by
        obtain ⟨⟨p, q⟩, h⟩ := i
        simp only at h
        apply Subtype.ext; simp only; ext <;> simp; omega }

theorem nonempty_HTot_tensor_equiv_Tot_of_d_eq_zero (C D : ModuleCochainComplex.Bounded k) (hC : ∀ p, C.d p = 0) (hD : ∀ q, D.d q = 0) (n : ℕ) :
    Nonempty (TotalComplexCohomology (C.tensor D) n ≃ₗ[k] Tot (C.tensor D) n) := by
  have hz : ∀ m, dTot (C.tensor D) m = 0 := by
    intro m
    refine LinearMap.ext fun c => funext fun ⟨⟨pp, q⟩, h⟩ => ?_
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    match pp, q, h with
    | 0, 0, h => omega
    | 0, q' + 1, h =>
      rw [dTot_apply_zero_succ]
      change (D.d q').lTensor (C.X 0) _ = 0
      rw [hD, LinearMap.lTensor_zero, LinearMap.zero_apply]
    | p' + 1, 0, h =>
      rw [dTot_apply_succ_zero]
      change (C.d p').rTensor (D.X 0) _ = 0
      rw [hC, LinearMap.rTensor_zero, LinearMap.zero_apply]
    | p' + 1, q' + 1, h =>
      rw [dTot_apply_succ_succ]
      change (C.d p').rTensor (D.X (q' + 1)) _ + ((-1 : ℤ) ^ (p' + 1)) • (D.d q').lTensor (C.X (p' + 1)) _ = 0
      rw [hC, hD, LinearMap.rTensor_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply,
        zero_add]
      exact zsmul_zero _
  have hB : TotalComplexCoboundaries (C.tensor D) n = ⊥ := by
    cases n with
    | zero => rfl
    | succ m =>
      change (LinearMap.range (dTot (C.tensor D) m)).comap (LinearMap.ker (dTot (C.tensor D) (m + 1))).subtype = ⊥
      rw [hz m, LinearMap.range_zero, Submodule.comap_bot, LinearMap.ker_eq_bot]
      exact Subtype.val_injective
  have hK : LinearMap.ker (dTot (C.tensor D) n) = ⊤ := by rw [hz n, LinearMap.ker_zero]
  exact ⟨Submodule.quotEquivOfEqBot _ hB ≪≫ₗ LinearEquiv.ofEq _ _ hK ≪≫ₗ Submodule.topEquiv⟩

set_option maxHeartbeats 12800000 in
theorem main (C D : ModuleCochainComplex.Bounded k)
    (hC : ∀ p, Module.Finite k (C.H p)) (hD : ∀ q, Module.Finite k (D.H q)) (n : ℕ) :
    Module.Finite k (TotalComplexCohomology (C.tensor D) n) ∧
      Module.finrank k (TotalComplexCohomology (C.tensor D) n) = ∑ i ∈ Finset.range (n + 1), C.cohomologyFinrank i * D.cohomologyFinrank (n - i) := by
  classical
  obtain ⟨E, σ, hσ0, hσ, e, he⟩ := ModuleCochainComplex.Bounded.exists_contractible_levelwise_equiv_prod C
  obtain ⟨E', σ', hσ0', hσ', e', he'⟩ := ModuleCochainComplex.Bounded.exists_contractible_levelwise_equiv_prod D
  let HC := HCx C
  let HD := HCx D
  let HH := HC.tensor HD
  let HE := HC.tensor E'
  let EH := E.tensor HD
  let EE := E.tensor E'
  let R2 := prodDoubleComplex EH EE
  let R1 := prodDoubleComplex HE R2

  let e1 : ∀ p q : ℕ, (C.tensor D).C p q ≃ₗ[k] (HH.C p q × R1.C p q) := fun p q =>
    (TensorProduct.congr (e p) (e' q)) ≪≫ₗ (TensorProduct.prodLeft k k (C.H p) (E.X p) (D.H q × E'.X q)) ≪≫ₗ
      ((TensorProduct.prodRight k k (C.H p) (D.H q) (E'.X q)).prodCongr
        (TensorProduct.prodRight k k (E.X p) (D.H q) (E'.X q))) ≪≫ₗ
      (LinearEquiv.prodAssoc k _ _ _)
  have he1 : ∀ (p q : ℕ) (a : C.X p) (b : D.X q), e1 p q (a ⊗ₜ[k] b) =
      ((e p a).1 ⊗ₜ (e' q b).1, ((e p a).1 ⊗ₜ (e' q b).2, ((e p a).2 ⊗ₜ (e' q b).1, (e p a).2 ⊗ₜ (e' q b).2))) := by
    intro p q a b
    rfl

  have hH1 : ∀ (p q : ℕ) (x : (C.tensor D).C p q),
      e1 (p + 1) q ((C.tensor D).dH p q x) = (HH.dH p q (e1 p q x).1, R1.dH p q (e1 p q x).2) := by
    intro p q x
    have : ((e1 (p + 1) q).toLinearMap ∘ₗ (C.tensor D).dH p q) =
        ((HH.dH p q).prodMap (R1.dH p q)) ∘ₗ (e1 p q).toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      change e1 (p + 1) q ((C.d p).rTensor (D.X q) (a ⊗ₜ[k] b)) = (HH.dH p q (e1 p q (a ⊗ₜ b)).1, R1.dH p q (e1 p q (a ⊗ₜ b)).2)
      rw [LinearMap.rTensor_tmul, he1, he1, he]
      change ((0 : C.H (p + 1)) ⊗ₜ[k] (e' q b).1, ((0 : C.H (p + 1)) ⊗ₜ[k] (e' q b).2,
          (E.d p (e p a).2 ⊗ₜ[k] (e' q b).1, E.d p (e p a).2 ⊗ₜ[k] (e' q b).2))) =
        ((0 : C.H p →ₗ[k] C.H (p + 1)).rTensor _ ((e p a).1 ⊗ₜ[k] (e' q b).1),
          ((0 : C.H p →ₗ[k] C.H (p + 1)).rTensor _ ((e p a).1 ⊗ₜ[k] (e' q b).2),
            ((E.d p).rTensor _ ((e p a).2 ⊗ₜ[k] (e' q b).1), (E.d p).rTensor _ ((e p a).2 ⊗ₜ[k] (e' q b).2))))
      simp only [LinearMap.rTensor_tmul, LinearMap.zero_apply]
    exact LinearMap.congr_fun this x
  have hV1 : ∀ (p q : ℕ) (x : (C.tensor D).C p q),
      e1 p (q + 1) ((C.tensor D).dV p q x) = (HH.dV p q (e1 p q x).1, R1.dV p q (e1 p q x).2) := by
    intro p q x
    have : ((e1 p (q + 1)).toLinearMap ∘ₗ (C.tensor D).dV p q) =
        ((HH.dV p q).prodMap (R1.dV p q)) ∘ₗ (e1 p q).toLinearMap := by
      apply TensorProduct.ext'
      intro a b
      change e1 p (q + 1) ((D.d q).lTensor (C.X p) (a ⊗ₜ[k] b)) = (HH.dV p q (e1 p q (a ⊗ₜ b)).1, R1.dV p q (e1 p q (a ⊗ₜ b)).2)
      rw [LinearMap.lTensor_tmul, he1, he1, he']
      change ((e p a).1 ⊗ₜ[k] (0 : D.H (q + 1)), ((e p a).1 ⊗ₜ[k] E'.d q (e' q b).2,
          ((e p a).2 ⊗ₜ[k] (0 : D.H (q + 1)), (e p a).2 ⊗ₜ[k] E'.d q (e' q b).2))) =
        ((0 : D.H q →ₗ[k] D.H (q + 1)).lTensor _ ((e p a).1 ⊗ₜ[k] (e' q b).1),
          ((E'.d q).lTensor _ ((e p a).1 ⊗ₜ[k] (e' q b).2),
            ((0 : D.H q →ₗ[k] D.H (q + 1)).lTensor _ ((e p a).2 ⊗ₜ[k] (e' q b).1), (E'.d q).lTensor _ ((e p a).2 ⊗ₜ[k] (e' q b).2))))
      simp only [LinearMap.lTensor_tmul, LinearMap.zero_apply]
    exact LinearMap.congr_fun this x

  obtain ⟨E1⟩ := DoubleComplex.nonempty_HTot_equiv_prod_of_levelwise_equiv_prod (C.tensor D) HH R1 e1 hH1 hV1 n
  obtain ⟨E2⟩ := DoubleComplex.nonempty_HTot_equiv_prod_of_levelwise_equiv_prod R1 HE R2
    (fun p q => LinearEquiv.refl k _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n
  obtain ⟨E3⟩ := DoubleComplex.nonempty_HTot_equiv_prod_of_levelwise_equiv_prod R2 EH EE
    (fun p q => LinearEquiv.refl k _) (fun _ _ _ => rfl) (fun _ _ _ => rfl) n

  have hidE : σ 0 ∘ₗ E.d 0 = LinearMap.id := LinearMap.ext hσ0
  have hidE' : σ' 0 ∘ₗ E'.d 0 = LinearMap.id := LinearMap.ext hσ0'
  have hsumE : ∀ p, σ (p + 1) ∘ₗ E.d (p + 1) + E.d p ∘ₗ σ p = LinearMap.id := fun p => LinearMap.ext (hσ p)
  have hsumE' : ∀ p, σ' (p + 1) ∘ₗ E'.d (p + 1) + E'.d p ∘ₗ σ' p = LinearMap.id := fun p => LinearMap.ext (hσ' p)
  haveI hHE : Subsingleton (TotalComplexCohomology HE n) := by
    refine DoubleComplex.subsingleton_HTot_of_colContraction HE (fun p q => (σ' q).lTensor (C.H p)) ?_ ?_ ?_ n
    · intro p x
      change (σ' 0).lTensor (C.H p) ((E'.d 0).lTensor (C.H p) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hidE', LinearMap.lTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ' (q + 1)).lTensor (C.H p) ((E'.d (q + 1)).lTensor (C.H p) x) + (E'.d q).lTensor (C.H p) ((σ' q).lTensor (C.H p) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
        ← LinearMap.add_apply, ← LinearMap.lTensor_add, hsumE', LinearMap.lTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ' q).lTensor (C.H (p + 1)) ((0 : C.H p →ₗ[k] C.H (p + 1)).rTensor _ x) =
        (0 : C.H p →ₗ[k] C.H (p + 1)).rTensor _ ((σ' q).lTensor (C.H p) x)
      rw [LinearMap.rTensor_zero, LinearMap.rTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  haveI hEH : Subsingleton (TotalComplexCohomology EH n) := by
    refine DoubleComplex.subsingleton_HTot_of_rowContraction EH (fun p q => (σ p).rTensor (D.H q)) ?_ ?_ ?_ n
    · intro q x
      change (σ 0).rTensor (D.H q) ((E.d 0).rTensor (D.H q) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hidE, LinearMap.rTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ (p + 1)).rTensor (D.H q) ((E.d (p + 1)).rTensor (D.H q) x) + (E.d p).rTensor (D.H q) ((σ p).rTensor (D.H q) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
        ← LinearMap.add_apply, ← LinearMap.rTensor_add, hsumE, LinearMap.rTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ p).rTensor (D.H (q + 1)) ((0 : D.H q →ₗ[k] D.H (q + 1)).lTensor _ x) =
        (0 : D.H q →ₗ[k] D.H (q + 1)).lTensor _ ((σ p).rTensor (D.H q) x)
      rw [LinearMap.lTensor_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  haveI hEE : Subsingleton (TotalComplexCohomology EE n) := by
    refine DoubleComplex.subsingleton_HTot_of_rowContraction EE (fun p q => (σ p).rTensor (E'.X q)) ?_ ?_ ?_ n
    · intro q x
      change (σ 0).rTensor (E'.X q) ((E.d 0).rTensor (E'.X q) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hidE, LinearMap.rTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ (p + 1)).rTensor (E'.X q) ((E.d (p + 1)).rTensor (E'.X q) x) + (E.d p).rTensor (E'.X q) ((σ p).rTensor (E'.X q) x) = x
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp,
        ← LinearMap.add_apply, ← LinearMap.rTensor_add, hsumE, LinearMap.rTensor_id, LinearMap.id_apply]
    · intro p q x
      change (σ p).rTensor (E'.X (q + 1)) ((E'.d q).lTensor _ x) = (E'.d q).lTensor _ ((σ p).rTensor (E'.X q) x)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  haveI hR2 : Subsingleton (TotalComplexCohomology R2 n) := E3.toEquiv.subsingleton_congr.mpr inferInstance
  haveI hR1 : Subsingleton (TotalComplexCohomology R1 n) := E2.toEquiv.subsingleton_congr.mpr inferInstance

  obtain ⟨E4⟩ := nonempty_HTot_tensor_equiv_Tot_of_d_eq_zero HC HD (fun _ => rfl) (fun _ => rfl) n
  haveI : ∀ i : Diag n, Module.Finite k (HH.C i.1.1 i.1.2) := fun i => by
    change Module.Finite k (C.H i.1.1 ⊗[k] D.H i.1.2); infer_instance
  haveI hfinTot : Module.Finite k (Tot HH n) := Module.Finite.pi
  haveI hfinHH : Module.Finite k (TotalComplexCohomology HH n) := Module.Finite.equiv E4.symm
  have hrkTot : Module.finrank k (Tot HH n) = ∑ i ∈ Finset.range (n + 1), C.cohomologyFinrank i * D.cohomologyFinrank (n - i) := by
    change Module.finrank k (∀ i : Diag n, C.H i.1.1 ⊗[k] D.H i.1.2) = _
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_tensorProduct]
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (Equiv.ofBijective (fun i : Diag n => (⟨i.1.1, by have := i.2; omega⟩ : Fin (n + 1)))
      ⟨fun i j hij => by
        obtain ⟨⟨a, b⟩, ha⟩ := i; obtain ⟨⟨c, d⟩, hc⟩ := j
        simp only [Fin.mk.injEq] at hij
        apply Subtype.ext; simp only at ha hc ⊢; ext <;> simp <;> omega,
       fun j => ⟨⟨(j.1, n - j.1), by have := j.2; simp; omega⟩, rfl⟩⟩) _ _
      (fun i => by
        obtain ⟨⟨a, b⟩, hab⟩ := i
        simp only [Equiv.ofBijective_apply]
        have : b = n - a := by simp at hab; omega
        subst this
        rfl))

  haveI : Module.Finite k (TotalComplexCohomology HH n × TotalComplexCohomology R1 n) := inferInstance
  refine ⟨Module.Finite.equiv E1.symm, ?_⟩
  rw [E1.finrank_eq, Module.finrank_prod, Module.finrank_zero_of_subsingleton (M := TotalComplexCohomology R1 n), add_zero,
    E4.finrank_eq, hrkTot]

end AlgKunneth
p2m_reactivate "FermatProofs.S_CochainCx_Bounded_finrank_HTot_tensor_eq_sum_mul.AlgKunneth"

theorem solution
    {k : Type u} [Field k] (C D : ModuleCochainComplex.Bounded k)
    (hC : ∀ p, Module.Finite k (C.H p)) (hD : ∀ q, Module.Finite k (D.H q)) (n : ℕ) :
    Module.Finite k (DoubleComplex.TotalComplexCohomology (C.tensor D) n) ∧
      Module.finrank k (DoubleComplex.TotalComplexCohomology (C.tensor D) n) =
        ∑ i ∈ Finset.range (n + 1), C.cohomologyFinrank i * D.cohomologyFinrank (n - i) :=
  AlgKunneth.main C D hC hD n
end S_CochainCx_Bounded_finrank_HTot_tensor_eq_sum_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem ModuleCochainComplex.Bounded.finrank_HTot_tensor_eq_sum_mul
    {k : Type u} [Field k] (C D : ModuleCochainComplex.Bounded k)
    (hC : ∀ p, Module.Finite k (C.H p)) (hD : ∀ q, Module.Finite k (D.H q)) (n : ℕ) :
    Module.Finite k (DoubleComplex.TotalComplexCohomology (C.tensor D) n) ∧
      Module.finrank k (DoubleComplex.TotalComplexCohomology (C.tensor D) n) =
        ∑ i ∈ Finset.range (n + 1), C.cohomologyFinrank i * D.cohomologyFinrank (n - i) := by p2m_exact_reverting @_root_.FermatProofs.S_CochainCx_Bounded_finrank_HTot_tensor_eq_sum_mul.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinrank_tensor_pullback_eq_sum_mul_of_isProper
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U
attribute [-simp] AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace KunnethDim

p2m_open "AlgebraicGeometry.OModulePresheaf~tensor~ker~zero"

set_option maxHeartbeats 6400000 in
theorem main
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (𝔚 : (pullback πX πY).OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
        ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).cechFinrank
        𝔚 n =
      ∑ i ∈ Finset.range (n + 1),
        (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i * (OModulePresheaf.ofModules πY G).cechFinrank 𝔙 (n - i) := by
  classical

  let p1 := pullback.fst πX πY
  let p2 := pullback.snd πX πY
  let π := p1 ≫ πX
  let N : (pullback πX πY).Modules := (Scheme.Modules.pullback p1).obj F ⊗ (Scheme.Modules.pullback p2).obj G
  have hN : Scheme.Modules.IsInvertible N :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.tensor_monoidalV2 (hF.pullback p1) (hG.pullback p2)
  haveI : IsSeparated π := inferInstance

  let 𝔄 := 𝔘.preimageFamily p1
  let 𝔅 := 𝔙.preimageFamily p2
  have isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j) := fun i j =>
    (AlgebraicGeometry.Scheme.isAffineOpen_and_exists_linearEquiv_tensor_sections_of_isPullback πX πY p1 p2
      (IsPullback.of_hasPullback πX πY) (𝔘.U i) (𝔘.isAffineOpen i) (𝔙.U j) (𝔙.isAffineOpen j)).1
  have hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤ := by
    apply le_antisymm le_top
    intro z _
    have h1 : p1.base z ∈ (⊤ : X.Opens) := trivial
    have h2 : p2.base z ∈ (⊤ : Y.Opens) := trivial
    rw [← 𝔘.iSup_eq_top] at h1
    rw [← 𝔙.iSup_eq_top] at h2
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i, j), ⟨hi, hj⟩⟩
  let 𝔓 := 𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov

  have hind : (OModulePresheaf.ofModules π N).cechFinrank 𝔚 n = (OModulePresheaf.ofModules π N).cechFinrank 𝔓 n := by
    have a := AlgebraicGeometry.OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso π (𝟙 _) N hN 𝔚 𝔚 n
    have b := AlgebraicGeometry.OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso π (𝟙 _) N hN 𝔚 𝔓 n
    exact a.symm.trans b

  have hqc : (OModulePresheaf.ofModules π N).IsQuasicoherent :=
    AlgebraicGeometry.OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial π N hN.1
  obtain ⟨⟨e0⟩, esucc⟩ :=
    AlgebraicGeometry.OModulePresheaf.nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent π N hqc 𝔄 𝔅 isAffineOpen_coverInter hcov

  let CF := ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πX F) 𝔘
    (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πX F) 𝔘)
  let CG := ModuleCochainComplex.Bounded.ofCech (OModulePresheaf.ofModules πY G) 𝔙
    (AlgebraicGeometry.OModulePresheaf.d_comp_d (OModulePresheaf.ofModules πY G) 𝔙)
  have hstrip := AlgebraicGeometry.OModulePresheaf.nonempty_HTot_biCech_strips_equiv_HTot_tensor_ofCech πX πY F hF G hG 𝔘 𝔙

  have hfinF := AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial πX F hF.1 𝔘
  have hfinG := AlgebraicGeometry.OModulePresheaf.cechFinite_ofModules_of_locallyTrivial πY G hG.1 𝔙
  have hCF : ∀ p, Module.Finite k (CF.H p) := by
    intro p
    cases p with
    | zero =>
      haveI : Module.Finite k (LinearMap.ker (CF.d 0)) := hfinF.1
      exact inferInstance
    | succ i => exact hfinF.2 i
  have hCG : ∀ q, Module.Finite k (CG.H q) := by
    intro q
    cases q with
    | zero =>
      haveI : Module.Finite k (LinearMap.ker (CG.d 0)) := hfinG.1
      exact inferInstance
    | succ i => exact hfinG.2 i

  obtain ⟨-, halg⟩ := ModuleCochainComplex.Bounded.finrank_HTot_tensor_eq_sum_mul CF CG hCF hCG n

  have hrkF : ∀ i, CF.cohomologyFinrank i = (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i := by
    intro i
    cases i with
    | zero =>
      rw [OModulePresheaf.cechFinrank_zero]
      exact (Submodule.quotEquivOfEqBot (CF.B 0) rfl).finrank_eq
    | succ i => rfl
  have hrkG : ∀ i, CG.cohomologyFinrank i = (OModulePresheaf.ofModules πY G).cechFinrank 𝔙 i := by
    intro i
    cases i with
    | zero =>
      rw [OModulePresheaf.cechFinrank_zero]
      exact (Submodule.quotEquivOfEqBot (CG.B 0) rfl).finrank_eq
    | succ i => rfl

  change (OModulePresheaf.ofModules π N).cechFinrank 𝔚 n = _
  rw [hind]
  have hmid : (OModulePresheaf.ofModules π N).cechFinrank 𝔓 n = Module.finrank k (DoubleComplex.TotalComplexCohomology (CF.tensor CG) n) := by
    obtain ⟨es⟩ := hstrip n
    cases n with
    | zero =>
      rw [OModulePresheaf.cechFinrank_zero, ← e0.finrank_eq, es.finrank_eq]
    | succ m =>
      obtain ⟨em⟩ := esucc m
      rw [OModulePresheaf.cechFinrank_succ, ← em.finrank_eq, es.finrank_eq]
  rw [hmid, halg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrkF, hrkG]

end KunnethDim

theorem solution
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (𝔚 : (pullback πX πY).OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
        ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).cechFinrank
        𝔚 n =
      ∑ i ∈ Finset.range (n + 1),
        (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i * (OModulePresheaf.ofModules πY G).cechFinrank 𝔙 (n - i) :=
  KunnethDim.main πX πY F hF G hG 𝔘 𝔙 𝔚 n
end S_AlgebraicGeometry_OModulePresheaf_cechFinrank_tensor_pullback_eq_sum_mul_of_isProper
end FermatProofs
end
section
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid
attribute [-instance] ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (G : Y.Modules) (hG : Scheme.Modules.IsInvertible G)
    (𝔘 : X.OrderedAffineCover) (𝔙 : Y.OrderedAffineCover) (𝔚 : (pullback πX πY).OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
        ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj G)).cechFinrank
        𝔚 n =
      ∑ i ∈ Finset.range (n + 1),
        (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i * (OModulePresheaf.ofModules πY G).cechFinrank 𝔙 (n - i) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinrank_tensor_pullback_eq_sum_mul_of_isProper.solution
end
