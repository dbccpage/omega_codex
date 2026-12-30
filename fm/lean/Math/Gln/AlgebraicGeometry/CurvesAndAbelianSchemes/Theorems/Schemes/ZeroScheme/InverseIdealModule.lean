import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RelativeCartierDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.InternalHomSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.CoefficientIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ModuleInclusionRange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IsoOfLocallySurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Dual
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.ModuleInvertible
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.CategoryTheory.Adjunction.Mates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.BraidEvaluationAndBidualIso
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_dual_iso_module_zeroSchemeIdeal
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_dual_iso_module_zeroSchemeIdeal.AlgebraicGeometry"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.Hom.app_smul Scheme.Modules.Hom Scheme Scheme.Modules Scheme.Modules.zeroSchemeIdeal Scheme.Modules.sectionDual Scheme.Modules.dual Scheme.Modules.IsInvertible"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.Hom.app_smul ringCatSheaf Hom Γ Modules.Hom affineOpens Modules Opens IdealSheafData Modules.zeroSchemeIdeal Modules.sectionDual Modules.dual Modules.IsInvertible"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul pushforward presheaf Hom isSheaf ofUnitSection ofUnitSection_injective ofUnitSection_smul restrictSection coeff coeffIdeal coeff_mem_coeffIdeal zeroSchemeIdeal sectionDual dual IsInvertible ihomEval map_ihomEval ihomEval_pre_app unitIsoSelf_hom_app ihomSectionsEquiv ihomSectionsEquiv_app_apply restrictUnitIso' restrictUnitIso_ι_hom_app_apply unitSection map_unitSection IsInvertible.isIso_of_locallySurjective IsInvertible.dual"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

namespace SectionDualIso

variable {X : Scheme.{u}} {M : X.Modules}

abbrev sVal (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens) : Γ(M, U) := s.app U (unitSection U)

lemma map_sVal (s : 𝟙_ X.Modules ⟶ M) {U V : X.Opens} (i : V ⟶ U) :
    M.presheaf.map i.op (sVal s U) = sVal s V := by
  have h := (NatTrans.naturality_apply s.mapPresheaf i.op (unitSection U)).symm
  rw [map_unitSection] at h
  exact h

lemma sectionDual_app (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens) (t : Γ(Scheme.Modules.dual M, U)) :
    (sectionDual s).app U t = ihomEval M (𝟙_ X.Modules) U (sVal s U) t := by
  change (MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)).hom.app U
      (((MonoidalClosed.pre s).app (𝟙_ X.Modules)).app U t) = _
  rw [unitIsoSelf_hom_app, ihomEval_pre_app]

lemma ofUnitSection_sectionDual_app (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens)
    (t : Γ(Scheme.Modules.dual M, U)) :
    ofUnitSection U ((sectionDual s).app U t) =
      coeff s U (ihomSectionsEquiv M (𝟙_ X.Modules) U t ≫ (restrictUnitIso' U.ι).hom) := by
  rw [sectionDual_app]
  have e1 := ihomSectionsEquiv_app_apply U t ⊤ (restrictSection s U)
  have e2 := restrictUnitIso_ι_hom_app_apply U ⊤
    ((ihomSectionsEquiv M (𝟙_ X.Modules) U t).app ⊤ (restrictSection s U))
  change _ = X.presheaf.map (eqToHom U.ι_image_top.symm).op
      ((restrictUnitIso' U.ι).hom.app ⊤
        ((ihomSectionsEquiv M (𝟙_ X.Modules) U t).app ⊤ (restrictSection s U)))
  rw [e2]
  change ihomEval M (𝟙_ X.Modules) U (sVal s U) t =
    (𝟙_ X.Modules).presheaf.map (eqToHom U.ι_image_top.symm).op
      ((ihomSectionsEquiv M (𝟙_ X.Modules) U t).app ⊤ (restrictSection s U))
  rw [e1, map_ihomEval]
  congr 1
  · exact (map_sVal s _).symm
  · change t = ((Scheme.Modules.dual M).presheaf.map _ ≫ (Scheme.Modules.dual M).presheaf.map _) t
    rw [← Functor.map_comp, ← op_comp,
      show (eqToHom U.ι_image_top.symm ≫ homOfLE (U.ι_image_le ⊤) : U ⟶ U) = 𝟙 U from
        Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    rfl

lemma sectionDual_app_mem (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (V : X.affineOpens) (t : Γ(Scheme.Modules.dual M, V.1)) :
    ofUnitSection V.1 ((sectionDual s).app V.1 t) ∈ (zeroSchemeIdeal s).ideal V := by
  rw [ofUnitSection_sectionDual_app]
  exact (hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).1 V (coeff_mem_coeffIdeal s V.1 _)

def pushUnit (I : X.IdealSheafData) : X.Modules :=
  (show SheafOfModules X.ringCatSheaf from
    (SheafOfModules.pushforward I.subschemeι.toRingCatSheafHom).obj
      (SheafOfModules.unit I.subscheme.ringCatSheaf))

def resMap (I : X.IdealSheafData) : 𝟙_ X.Modules ⟶ pushUnit I :=
  I.subschemeι.unitToPushforwardUnit

lemma resMap_app_moduleι_app (I : X.IdealSheafData) (U : X.Opens) (y : Γ(I.module, U)) :
    (resMap I).app U (I.moduleι.app U y) = 0 := by
  change ((kernel.ι I.subschemeι.unitToPushforwardUnit ≫ I.subschemeι.unitToPushforwardUnit).val.app
    (Opposite.op U)) y = 0
  rw [kernel.condition]
  first
    | rfl
    | simp

lemma resMap_app_sectionDual_app (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (U : X.Opens) (t : Γ(Scheme.Modules.dual M, U)) :
    (resMap (zeroSchemeIdeal s)).app U ((sectionDual s).app U t) = 0 := by
  change (sectionDual s ≫ resMap (zeroSchemeIdeal s)).app U t = 0
  refine TopCat.Presheaf.IsSheaf.section_ext (pushUnit (zeroSchemeIdeal s)).isSheaf
    (U := Opposite.op U) ?_
  intro x hx
  obtain ⟨V, hxV, hVU, -⟩ := hM.exists_restrict_iso hx
  refine ⟨V.1, hVU, hxV, ?_⟩
  rw [map_zero]
  have nat := (NatTrans.naturality_apply (sectionDual s ≫ resMap (zeroSchemeIdeal s)).mapPresheaf
    (homOfLE hVU).op t).symm
  refine nat.trans ?_
  change (resMap (zeroSchemeIdeal s)).app V.1 ((sectionDual s).app V.1
    ((Scheme.Modules.dual M).presheaf.map (homOfLE hVU).op t)) = 0
  obtain ⟨y, hy⟩ : (sectionDual s).app V.1
      ((Scheme.Modules.dual M).presheaf.map (homOfLE hVU).op t) ∈
        Set.range ((zeroSchemeIdeal s).moduleι.app V) := by
    rw [((zeroSchemeIdeal s).range_moduleIota_app_and_injective V).1]
    exact sectionDual_app_mem hM s V _
  rw [← hy]
  exact resMap_app_moduleι_app (zeroSchemeIdeal s) V.1 y

lemma sectionDual_comp_eq_zero (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M) :
    @CategoryStruct.comp (SheafOfModules X.ringCatSheaf) _
      (Scheme.Modules.dual M) (SheafOfModules.unit X.ringCatSheaf) _ (sectionDual s)
      (zeroSchemeIdeal s).subschemeι.unitToPushforwardUnit = 0 := by
  apply SheafOfModules.hom_ext
  ext U t
  first
    | exact resMap_app_sectionDual_app hM s U.unop t
    | simpa using resMap_app_sectionDual_app hM s U.unop t

lemma isIso_of_comp_moduleι_eq (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (I : X.IdealSheafData) (hI : zeroSchemeIdeal s = I) (hZ : I.IsInvertible)
    (ψ₀ : Scheme.Modules.dual M ⟶ I.module) (hψ₀ : ψ₀ ≫ I.moduleι = sectionDual s) :
    IsIso ψ₀ := by
  refine (IsInvertible.dual hM).1.isIso_of_locallySurjective hZ.isInvertible_module ψ₀ ?_
  intro U y x hx
  obtain ⟨V, hxV, hVU, ⟨τ⟩⟩ := hM.exists_restrict_iso hx
  refine ⟨V.1, hVU, hxV, ?_⟩
  obtain ⟨hspan, -⟩ := (hM.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq s).2 V τ
  rw [hI] at hspan
  have hmem : ofUnitSection V.1 (I.moduleι.app V.1 (I.module.presheaf.map (homOfLE hVU).op y)) ∈
      Ideal.span {coeff s V.1 τ.hom} := by
    rw [← hspan]
    have hr : I.moduleι.app V.1 (I.module.presheaf.map (homOfLE hVU).op y) ∈
        Set.range (I.moduleι.app V) := ⟨_, rfl⟩
    rw [(I.range_moduleIota_app_and_injective V).1] at hr
    exact hr
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Γ(Scheme.Modules.dual M, V.1),
      ihomSectionsEquiv M (𝟙_ X.Modules) V.1 t₀ = τ.hom ≫ (restrictUnitIso' V.1.ι).inv :=
    ⟨_, AddEquiv.apply_symm_apply _ _⟩
  refine ⟨a • t₀, ?_⟩
  apply (I.range_moduleIota_app_and_injective V).2
  apply ofUnitSection_injective V.1
  change ofUnitSection V.1 ((ψ₀ ≫ I.moduleι).app V.1 (a • t₀)) =
    ofUnitSection V.1 (I.moduleι.app V.1 (I.module.presheaf.map (homOfLE hVU).op y))
  rw [← ha, hψ₀, Scheme.Modules.Hom.app_smul, ofUnitSection_smul, ofUnitSection_sectionDual_app,
    ht₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem exists_dual_iso (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (zeroSchemeIdeal s).IsInvertible) :
    ∃ ψ : Scheme.Modules.dual M ≅ (zeroSchemeIdeal s).module,
      ψ.hom ≫ (zeroSchemeIdeal s).moduleι = sectionDual s := by
  have h0 := sectionDual_comp_eq_zero hM s
  let ψ₀ : Scheme.Modules.dual M ⟶ (zeroSchemeIdeal s).module :=
    kernel.lift (C := SheafOfModules X.ringCatSheaf)
      (zeroSchemeIdeal s).subschemeι.unitToPushforwardUnit (sectionDual s) h0
  have hψ₀ : ψ₀ ≫ (zeroSchemeIdeal s).moduleι = sectionDual s :=
    kernel.lift_ι (C := SheafOfModules X.ringCatSheaf)
      (zeroSchemeIdeal s).subschemeι.unitToPushforwardUnit (sectionDual s) h0
  haveI : IsIso ψ₀ := isIso_of_comp_moduleι_eq hM s _ rfl hZ ψ₀ hψ₀
  exact ⟨asIso ψ₀, hψ₀⟩

end SectionDualIso

end AlgebraicGeometry.Scheme.Modules

end

theorem solution
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible) :
    ∃ ψ : Scheme.Modules.dual M ≅ (Scheme.Modules.zeroSchemeIdeal s).module,
      ψ.hom ≫ (Scheme.Modules.zeroSchemeIdeal s).moduleι = Scheme.Modules.sectionDual s :=
  AlgebraicGeometry.Scheme.Modules.SectionDualIso.exists_dual_iso hM s hZ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_dual_iso_module_zeroSchemeIdeal
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_dual_iso_module_zeroSchemeIdeal
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible) :
    ∃ ψ : Scheme.Modules.dual M ≅ (Scheme.Modules.zeroSchemeIdeal s).module,
      ψ.hom ≫ (Scheme.Modules.zeroSchemeIdeal s).moduleι = Scheme.Modules.sectionDual s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_dual_iso_module_zeroSchemeIdeal.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_invModule_zeroSchemeIdeal
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe v u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory"

section MC
p2m_open "CategoryTheory.MonoidalClosed CategoryTheory.BraidedCategory"

namespace ZeroSchemeBidual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

def toBidual (M : C) : M ⟶ (ihom ((ihom M).obj (𝟙_ C))).obj (𝟙_ C) :=
  MonoidalClosed.curry ((β_ ((ihom M).obj (𝟙_ C)) M).hom ≫ (ihom.ev M).app (𝟙_ C))

omit [BraidedCategory C] in

theorem unitIsoSelf_inv (X : C) :
    (MonoidalClosed.unitIsoSelf X).inv = MonoidalClosed.curry (λ_ X).hom := by
  have h := unit_conjugateEquiv (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
    (leftUnitorNatIso C).hom X
  dsimp at h
  erw [Category.id_comp] at h
  change (conjugateEquiv (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
    (leftUnitorNatIso C).hom).app X = _
  rw [h, MonoidalClosed.curry_eq]
  rfl

omit [BraidedCategory C] in

theorem uncurry_eq_of_comp_unitIsoSelf_hom {X Y : C} (k : Y ⟶ (ihom (𝟙_ C)).obj X) (m : Y ⟶ X)
    (h : k ≫ (MonoidalClosed.unitIsoSelf X).hom = m) :
    MonoidalClosed.uncurry k = (λ_ Y).hom ≫ m := by
  have hk : k = m ≫ MonoidalClosed.curry (λ_ X).hom := by
    rw [← unitIsoSelf_inv, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hk, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    leftUnitor_naturality]

theorem comp_toBidual_comp_pre_eq_curry' {M I : C} (s : 𝟙_ C ⟶ M) (ι : I ⟶ 𝟙_ C)
    (ψ : (ihom M).obj (𝟙_ C) ≅ I)
    (hψ : ψ.hom ≫ ι = (MonoidalClosed.pre s).app (𝟙_ C) ≫
      (MonoidalClosed.unitIsoSelf (𝟙_ C)).hom) :
    s ≫ toBidual M ≫ (MonoidalClosed.pre ψ.inv).app (𝟙_ C) = MonoidalClosed.curry' ι := by
  have hsev : s ▷ ((ihom M).obj (𝟙_ C)) ≫ (ihom.ev M).app (𝟙_ C) = (λ_ _).hom ≫ ψ.hom ≫ ι := by
    rw [show s ▷ ((ihom M).obj (𝟙_ C)) ≫ (ihom.ev M).app (𝟙_ C) =
      MonoidalClosed.uncurry ((MonoidalClosed.pre s).app (𝟙_ C)) from
        (MonoidalClosed.uncurry_pre s (𝟙_ C)).symm]
    exact uncurry_eq_of_comp_unitIsoSelf_hom _ _ hψ.symm
  symm
  rw [MonoidalClosed.curry', MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre_app, toBidual, MonoidalClosed.uncurry_curry,
    whisker_exchange_assoc, braiding_naturality_right_assoc]
  calc (ρ_ I).hom ≫ ι = ψ.inv ▷ 𝟙_ C ≫ (ρ_ _).hom ≫ ψ.hom ≫ ι := by
        rw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    _ = ψ.inv ▷ 𝟙_ C ≫ (β_ _ _).hom ≫ (λ_ _).hom ≫ ψ.hom ≫ ι := by
        rw [← braiding_leftUnitor]; simp only [Category.assoc]
    _ = _ := by
        congr 2
        exact hsev.symm

end ZeroSchemeBidual

end MC

open AlgebraicGeometry

namespace ZeroSchemeInvModuleIso

variable {X : Scheme.{u}} {M : X.Modules}

theorem exists_iso_of_psi (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (I : X.IdealSheafData)
    (ψ : Scheme.Modules.dual M ≅ I.module) (hψ : ψ.hom ≫ I.moduleι = Scheme.Modules.sectionDual s) :
    ∃ e : M ≅ I.invModule, s ≫ e.hom = I.invModuleSection := by
  have h1 : IsIso (ZeroSchemeBidual.toBidual M) := (hM.isIso_ev_app_and_isIso_curry_braiding_ev).2
  let e : M ⟶ I.invModule := ZeroSchemeBidual.toBidual M ≫ (MonoidalClosed.pre ψ.inv).app (𝟙_ X.Modules)
  have h2 : IsIso ((MonoidalClosed.pre ψ.inv).app (𝟙_ X.Modules)) :=
    ⟨⟨(MonoidalClosed.pre ψ.hom).app (𝟙_ X.Modules), by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id]; rfl, by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id]; rfl⟩⟩
  haveI : IsIso e := IsIso.comp_isIso' h1 h2
  refine ⟨asIso e, ?_⟩
  change s ≫ ZeroSchemeBidual.toBidual M ≫ (MonoidalClosed.pre ψ.inv).app (𝟙_ X.Modules) = MonoidalClosed.curry' I.moduleι
  exact ZeroSchemeBidual.comp_toBidual_comp_pre_eq_curry' s I.moduleι ψ hψ

end ZeroSchemeInvModuleIso

theorem solution
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible) :
    ∃ e : M ≅ (Scheme.Modules.zeroSchemeIdeal s).invModule,
      s ≫ e.hom = (Scheme.Modules.zeroSchemeIdeal s).invModuleSection := by
  obtain ⟨ψ, hψ⟩ := hM.exists_dual_iso_module_zeroSchemeIdeal s hZ
  exact ZeroSchemeInvModuleIso.exists_iso_of_psi hM s _ ψ hψ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_invModule_zeroSchemeIdeal
end FermatProofs
end
section
attribute [-instance] SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_iso_invModule_zeroSchemeIdeal
    {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ X.Modules ⟶ M)
    (hZ : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible) :
    ∃ e : M ≅ (Scheme.Modules.zeroSchemeIdeal s).invModule,
      s ≫ e.hom = (Scheme.Modules.zeroSchemeIdeal s).invModuleSection := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_iso_invModule_zeroSchemeIdeal.solution
end
