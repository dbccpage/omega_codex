import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroSchemeBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.VanishingIffSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupportMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.IsoOfFramesMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverComap
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorThroughStalkQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_isIso_pullbackSection_of_surjective

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace InvertibleIsoNakayama

theorem ne_zero_of_isIso {k : Type} [Field k] {N : (Spec (CommRingCat.of k)).Modules}
    (f : 𝟙_ (Spec (CommRingCat.of k)).Modules ⟶ N) [IsIso f] : f ≠ 0 := by
  intro hf
  subst hf
  have h1 : 𝟙 (𝟙_ (Spec (CommRingCat.of k)).Modules) = 0 := by
    rw [← IsIso.hom_inv_id (0 : 𝟙_ (Spec (CommRingCat.of k)).Modules ⟶ N), Limits.zero_comp]
  have h2 := congrArg (fun φ => Scheme.Modules.ofUnitSection ⊤ (Scheme.Modules.Hom.app φ ⊤ (Scheme.Modules.toUnitSection ⊤ 1))) h1
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h2
  have h3 : (1 : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := h2
  have h4 : (1 : k) = 0 := by
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom h3
    simpa using this
  exact one_ne_zero h4

theorem isIso_pullbackSection_comp {X Y Z : Scheme.{0}} (a : Z ⟶ Y) (g : Y ⟶ X) {P : X.Modules}
    (s : 𝟙_ X.Modules ⟶ P) (hs : IsIso (Scheme.Modules.pullbackSection g s)) :
    IsIso (Scheme.Modules.pullbackSection (a ≫ g) s) := by
  haveI i0 : IsIso (Scheme.Modules.pullbackSection g s) := hs
  have h1 : (Scheme.Modules.pullback g).map s =
      (Scheme.Modules.pullbackUnitIso g).hom ≫ Scheme.Modules.pullbackSection g s := by
    simp [Scheme.Modules.pullbackSection_def]
  haveI i1 : IsIso ((Scheme.Modules.pullback g).map s) := by
    rw [h1]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance i0
  haveI i2 : IsIso ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullback g).map s)) := Functor.map_isIso _ _
  haveI i2' : IsIso ((Scheme.Modules.pullbackComp a g).hom.app P) := Iso.isIso_hom ((Scheme.Modules.pullbackComp a g).app P)
  haveI i3 : IsIso ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullback g).map s) ≫
      (Scheme.Modules.pullbackComp a g).hom.app P) := @IsIso.comp_isIso _ _ _ _ _ _ _ i2 i2'
  have h2 : (Scheme.Modules.pullbackComp a g).hom.app _ ≫ (Scheme.Modules.pullback (a ≫ g)).map s =
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback g).map s) ≫ (Scheme.Modules.pullbackComp a g).hom.app P :=
    ((Scheme.Modules.pullbackComp a g).hom.naturality s).symm
  rw [← h2] at i3
  haveI i2'' : IsIso ((Scheme.Modules.pullbackComp a g).hom.app (𝟙_ X.Modules)) :=
    Iso.isIso_hom ((Scheme.Modules.pullbackComp a g).app _)
  haveI i4 : IsIso ((Scheme.Modules.pullback (a ≫ g)).map s) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ ((Scheme.Modules.pullbackComp a g).hom.app _) _ i2'' i3
  rw [Scheme.Modules.pullbackSection_def]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance i4

end InvertibleIsoNakayama

theorem solution
    {X Z : Scheme.{0}} (g : Z ⟶ X) (hg : Function.Surjective g.base)
    (P : X.Modules) (hP : Scheme.Modules.IsInvertible P) (s : 𝟙_ X.Modules ⟶ P)
    (hs : IsIso (Scheme.Modules.pullbackSection g s)) :
    IsIso s := by
  classical

  have hsupp : ∀ x : X, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
    intro x hx
    obtain ⟨z, rfl⟩ := hg x
    let pt : Spec (CommRingCat.of (IsLocalRing.ResidueField ↑(Z.presheaf.stalk z))) ⟶ X :=
      Z.fromSpecResidueField z ≫ g
    have hiso : IsIso (Scheme.Modules.pullbackSection pt s) := InvertibleIsoNakayama.isIso_pullbackSection_comp _ g s hs
    have hne := InvertibleIsoNakayama.ne_zero_of_isIso (Scheme.Modules.pullbackSection pt s)
    apply hne
    rw [AlgebraicGeometry.Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support_monoidalV2 hP s pt]
    have hb : pt.base (IsLocalRing.closedPoint _) = g.base z := by
      show g.base ((Z.fromSpecResidueField z).base _) = g.base z
      rw [Scheme.fromSpecResidueField_apply]
    rw [hb]
    exact hx
  have hdis : Disjoint ((⊤ : X.Opens) : Set X) (Scheme.Modules.zeroSchemeIdeal s).support :=
    Set.disjoint_left.mpr fun x _ hx => hsupp x hx
  have hq := AlgebraicGeometry.Scheme.Modules.IsInvertible.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal_monoidalV2 hP s ⊤ hdis
  have hp : Scheme.Modules.IsFrameOn (Scheme.Modules.unitSection (⊤ : X.Opens)) ⊤ :=
    Scheme.Modules.isFrameOn_unitSection ⊤
  exact AlgebraicGeometry.Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top_monoidalV2 s
    (fun _ : Unit => (⊤ : X.Opens)) (by simp) (fun _ => Scheme.Modules.unitSection ⊤)
    (fun _ => s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) (fun _ => hp) (fun _ => hq) (fun _ => rfl)
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_isIso_pullbackSection_of_surjective
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_isIso_pullbackSection_of_surjective
    {X Z : Scheme.{0}} (g : Z ⟶ X) (hg : Function.Surjective g.base)
    (P : X.Modules) (hP : Scheme.Modules.IsInvertible P) (s : 𝟙_ X.Modules ⟶ P)
    (hs : IsIso (Scheme.Modules.pullbackSection g s)) :
    IsIso s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_isIso_pullbackSection_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_forall_exists_pullbackSection_eq_iff_exists_comp_eq_of_mem_range
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation Opposite"

namespace SeesawUnit

theorem unit_hom_ext {X : Scheme.{0}} {M : X.Modules} (c c' : 𝟙_ X.Modules ⟶ M)
    (h : (c.app ⊤) (1 : Γ(X, ⊤)) = (c'.app ⊤) (1 : Γ(X, ⊤))) : c = c' := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  have hU : (1 : X.ringCatSheaf.val.obj U) =
      (SheafOfModules.unit X.ringCatSheaf).val.map (homOfLE (le_top (a := U.unop))).op
        (1 : X.ringCatSheaf.val.obj (op ⊤)) :=
    (PresheafOfModules.unit_map_one _ (homOfLE (le_top (a := U.unop))).op).symm
  rw [hU, PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]
  exact congrArg (fun y => (M.val.map (homOfLE (le_top (a := U.unop))).op) y) h

theorem exists_unit_hom_app_top {X : Scheme.{0}} (M : X.Modules) (s : Γ(M, ⊤)) :
    ∃ φ : 𝟙_ X.Modules ⟶ M, (φ.app ⊤) (1 : Γ(X, ⊤)) = s := by
  let σ : M.val.sections := PresheafOfModules.sectionsMk
    (fun U => M.presheaf.map (homOfLE (le_top (a := U.unop))).op s)
    (fun U V g => by
      show M.presheaf.map g (M.presheaf.map (homOfLE (le_top (a := U.unop))).op s) =
        M.presheaf.map (homOfLE (le_top (a := V.unop))).op s
      rw [← CategoryTheory.comp_apply, ← M.presheaf.map_comp]
      congr 1)
  refine ⟨M.unitHomEquiv.symm σ, ?_⟩
  have h1 := SheafOfModules.unitHomEquiv_apply_coe M (M.unitHomEquiv.symm σ) (op ⊤)
  rw [Equiv.apply_symm_apply] at h1
  have h2 : σ.val (op ⊤) = s := by
    show M.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op s = s
    rw [show (homOfLE (le_top (a := (⊤ : X.Opens)))).op = 𝟙 (op ⊤) from Subsingleton.elim _ _, M.presheaf.map_id]
    rfl
  rw [← h2, h1]
  rfl

theorem app_top_conj_pullback_map {X Y : Scheme.{0}} (g : X ⟶ Y) (C : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules) :
    (((Scheme.Modules.pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map C ≫
        (Scheme.Modules.pullbackUnitIso g).hom).app ⊤) (1 : Γ(X, ⊤)) =
      g.appTop ((C.app ⊤) (1 : Γ(Y, ⊤))) := by
  set D := (Scheme.Modules.pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map C ≫
        (Scheme.Modules.pullbackUnitIso g).hom with hD
  have hcomm : (Scheme.Modules.pullback g).map C ≫ (Scheme.Modules.pullbackUnitIso g).hom =
      (Scheme.Modules.pullbackUnitIso g).hom ≫ D := by
    simp [hD]
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  let U : (𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward g).obj (𝟙_ X.Modules)) :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  have hT : adj.homEquiv _ _ (Scheme.Modules.pullbackUnitIso g).hom = U :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit (φ := g.toRingCatSheafHom)
  have h1 := adj.homEquiv_naturality_left C (Scheme.Modules.pullbackUnitIso g).hom
  have h2 := adj.homEquiv_naturality_right (Scheme.Modules.pullbackUnitIso g).hom D
  rw [hcomm] at h1
  have key : U ≫ (Scheme.Modules.pushforward g).map D = C ≫ U := by
    rw [← hT]
    exact h2.symm.trans h1
  have h3 := congrArg (fun φ : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward g).obj (𝟙_ X.Modules) =>
    (Scheme.Modules.Hom.app φ ⊤) (1 : Γ(Y, ⊤))) key
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply] at h3

  have h4 : (D.app ⊤) ((U.app ⊤) (1 : Γ(Y, ⊤))) = g.appTop ((C.app ⊤) (1 : Γ(Y, ⊤))) := h3
  have hU1 : ∀ x : Γ(Y, ⊤), (U.app ⊤) x = g.appTop x := fun x => rfl
  rw [hU1, map_one] at h4
  exact h4

theorem forall_exists_iff_nonempty_iso {XB Xk : Scheme.{0}} (g : Xk ⟶ XB) (hg : Function.Surjective g.base)
    (FB : XB.Modules) (hFB : Scheme.Modules.IsInvertible FB) (Fk : Xk.Modules)
    (e : (Scheme.Modules.pullback g).obj FB ≅ Fk) (hk : Nonempty (Fk ≅ 𝟙_ Xk.Modules))
    (hlift : ∀ r : Γ(Xk, ⊤), ∃ r' : Γ(XB, ⊤), g.appTop r' = r) :
    (∀ sk : 𝟙_ Xk.Modules ⟶ Fk, ∃ s : 𝟙_ XB.Modules ⟶ FB, Scheme.Modules.pullbackSection g s ≫ e.hom = sk) ↔
      Nonempty (FB ≅ 𝟙_ XB.Modules) := by
  constructor
  · intro H
    obtain ⟨ψ⟩ := hk
    obtain ⟨s, hs⟩ := H ψ.inv
    have hps : Scheme.Modules.pullbackSection g s = ψ.inv ≫ e.inv := by
      rw [← hs, Category.assoc, e.hom_inv_id, Category.comp_id]
    have : IsIso (Scheme.Modules.pullbackSection g s) := by rw [hps]; infer_instance
    have := Scheme.Modules.IsInvertible.isIso_of_isIso_pullbackSection_of_surjective g hg FB hFB s this
    exact ⟨(asIso s).symm⟩
  · rintro ⟨φB⟩ sk
    let ψ : Fk ≅ 𝟙_ Xk.Modules :=
      e.symm ≪≫ (Scheme.Modules.pullback g).mapIso φB ≪≫ Scheme.Modules.pullbackUnitIso g
    let c : 𝟙_ Xk.Modules ⟶ 𝟙_ Xk.Modules := sk ≫ ψ.hom
    obtain ⟨r', hr'⟩ := hlift ((c.app ⊤) (1 : Γ(Xk, ⊤)))
    obtain ⟨C, hC⟩ := exists_unit_hom_app_top (𝟙_ XB.Modules) r'
    refine ⟨C ≫ φB.inv, ?_⟩
    have hD : (Scheme.Modules.pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map C ≫
        (Scheme.Modules.pullbackUnitIso g).hom = c := by
      apply unit_hom_ext
      refine (app_top_conj_pullback_map g C).trans ?_

      refine Eq.trans ?_ hr'
      exact congrArg (fun x => g.appTop x) hC
    simp only [Scheme.Modules.pullbackSection_def]
    have : sk = c ≫ ψ.inv := by simp [c]
    rw [this, ← hD]
    simp [ψ]

end SeesawUnit

namespace SeesawGeo

noncomputable def isoOfIsoPullback {X Y : Scheme.{0}} (i : Y ⟶ X) [IsIso i] {P Q : X.Modules}
    (e : (Scheme.Modules.pullback i).obj P ≅ (Scheme.Modules.pullback i).obj Q) : P ≅ Q :=
  ((Scheme.Modules.pullbackId X).app P).symm ≪≫
    (Scheme.Modules.pullbackCongr (show 𝟙 X = inv i ≫ i by simp)).app P ≪≫
    ((Scheme.Modules.pullbackComp (inv i) i).app P).symm ≪≫
    (Scheme.Modules.pullback (inv i)).mapIso e ≪≫
    (Scheme.Modules.pullbackComp (inv i) i).app Q ≪≫
    (Scheme.Modules.pullbackCongr (show inv i ≫ i = 𝟙 X by simp)).app Q ≪≫
    (Scheme.Modules.pullbackId X).app Q

theorem nonempty_iso_unit_of_isLocalRing (R : Type) [CommRing R] [IsLocalRing R]
    (L : (Spec (CommRingCat.of R)).Modules) (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ 𝟙_ (Spec (CommRingCat.of R)).Modules) := by
  obtain ⟨U, hU, ⟨eU⟩⟩ := hL.exists_trivialization (IsLocalRing.closedPoint R)
  have hU' : U = ⊤ := (IsLocalRing.closed_point_mem_iff (R := R)).mp hU
  subst hU'
  haveI : IsIso (⊤ : (Spec (CommRingCat.of R)).Opens).ι := (Scheme.topIso _).isIso_hom
  exact ⟨isoOfIsoPullback (⊤ : (Spec (CommRingCat.of R)).Opens).ι
    (eU ≪≫ (Scheme.Modules.pullbackUnitIso (⊤ : (Spec (CommRingCat.of R)).Opens).ι).symm)⟩

theorem locIsoOnBase_iff_of_isLocalRing {B : Type} [CommRing B] [IsLocalRing B] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of B)) (P Q : X.Modules) :
    LocIsoOnBase q P Q ↔ Nonempty (P ≅ Q) := by
  constructor
  · intro h
    obtain ⟨U, hU, ⟨e⟩⟩ := h (IsLocalRing.closedPoint B)
    have hU' : U = ⊤ := (IsLocalRing.closed_point_mem_iff (R := B)).mp hU
    subst hU'
    rw [Scheme.Hom.preimage_top] at e
    haveI : IsIso (⊤ : X.Opens).ι := (Scheme.topIso _).isIso_hom
    exact ⟨isoOfIsoPullback (⊤ : X.Opens).ι e⟩
  · rintro ⟨e⟩ s
    exact ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

theorem isLocalRing_quotient {R : Type} [CommRing R] [IsLocalRing R] (J : Ideal R)
    (hJ : J ≤ IsLocalRing.maximalIdeal R) : IsLocalRing (R ⧸ J) := by
  have hJt : J ≠ ⊤ := fun h => IsLocalRing.maximalIdeal.isMaximal R |>.ne_top (top_le_iff.mp (h ▸ hJ))
  haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJt
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

theorem subsingleton_primeSpectrum_quotient {R : Type} [CommRing R] [IsLocalRing R] (J : Ideal R)
    (hJ : J ≤ IsLocalRing.maximalIdeal R) (hJN : ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ J) :
    Subsingleton (PrimeSpectrum (R ⧸ J)) := by
  obtain ⟨n, hn⟩ := hJN

  have key : ∀ p : PrimeSpectrum (R ⧸ J), p.asIdeal = (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk J) := by
    intro p
    have hle : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk J) ≤ p.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hrn : (Ideal.Quotient.mk J r) ^ n = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact hn (Ideal.pow_mem_pow hr n)
      exact p.isPrime.mem_of_pow_mem n (by rw [hrn]; exact zero_mem _)
    have hmax : ((IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk J)).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
          (IsLocalRing.maximalIdeal.isMaximal R) with h | h
      · exfalso
        have h2 : Ideal.comap (Ideal.Quotient.mk J) ((IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk J)) =
            IsLocalRing.maximalIdeal R := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            Ideal.mk_ker]
          exact sup_eq_left.mpr hJ
        rw [h, Ideal.comap_top] at h2
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top h2.symm
      · exact h
    exact (hmax.eq_of_le p.isPrime.ne_top hle).symm
  exact ⟨fun p q => PrimeSpectrum.ext (by rw [key p, key q])⟩

end SeesawGeo

namespace SeesawMain

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f) in
theorem sliceAt_fst : sliceAt f x ≫ pullback.fst f f = pullback.fst f t := by
  unfold sliceAt
  exact pullback.lift_fst _ _ _

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f) in
theorem sliceAt_snd : sliceAt f x ≫ pullback.snd f f = pullback.snd f t ≫ x.1 := by
  unfold sliceAt
  exact pullback.lift_snd _ _ _

theorem trivLink (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A)
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (R : Type) [CommRing R] (bR : Spec (CommRingCat.of R) ⟶ A)
    (J : Ideal R) (hloc : IsLocalRing (R ⧸ J)) :
    (∃ t : Spec (CommRingCat.of (R ⧸ J)) ⟶ KM, t ≫ κ = Scheme.TwoAffineOpenCover.specMap R (R ⧸ J) ≫ bR) ↔
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj
        ((Scheme.Modules.pullback (sliceAt f (⟨bR, rfl⟩ : SchemeHomOver (bR ≫ f) f))).obj
          (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)) ≅ 𝟙_ _) := by
  haveI := hloc

  let tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
  let xR : SchemeHomOver tR f := ⟨bR, rfl⟩
  let π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
  let spB : Spec (CommRingCat.of (R ⧸ J)) ⟶ Spec (CommRingCat.of R) := Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)
  let bB : Spec (CommRingCat.of (R ⧸ J)) ⟶ A := spB ≫ bR
  let tB : Spec (CommRingCat.of (R ⧸ J)) ⟶ Spec (CommRingCat.of K) := spB ≫ tR
  let xB : SchemeHomOver tB f := ⟨bB, Category.assoc _ _ _⟩
  let F' : (pullback f f).Modules := mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N
  let SΛ : (pullback f tB).Modules := (Scheme.Modules.pullback (sliceAt f xB)).obj (mumfordBundle f L M)
  let SB : (pullback f tB).Modules := (Scheme.Modules.pullback (sliceAt f xB)).obj F'
  let FB := (Scheme.Modules.pullback (pullback.fst π spB)).obj ((Scheme.Modules.pullback (sliceAt f xR)).obj F')
  show (∃ t : Spec (CommRingCat.of (R ⧸ J)) ⟶ KM, t ≫ κ = bB) ↔ Nonempty (FB ≅ 𝟙_ _)

  have e1 : (∃ t : Spec (CommRingCat.of (R ⧸ J)) ⟶ KM, t ≫ κ = bB) ↔ Nonempty (SΛ ≅ 𝟙_ _) := by
    rw [hK (R ⧸ J) tB xB, isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit K f L M hM (R ⧸ J) tB xB,
      SeesawGeo.locIsoOnBase_iff_of_isLocalRing]

  have hsl : sliceAt f xB ≫ pullback.snd f f = pullback.snd f tB ≫ bB := sliceAt_snd f xB
  obtain ⟨ν⟩ := SeesawGeo.nonempty_iso_unit_of_isLocalRing (R ⧸ J) ((Scheme.Modules.pullback bB).obj N) (hN.pullback bB)
  let τ : (Scheme.Modules.pullback (sliceAt f xB)).obj ((Scheme.Modules.pullback (pullback.snd f f)).obj N) ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackComp (sliceAt f xB) (pullback.snd f f)).app N ≪≫
      (Scheme.Modules.pullbackCongr hsl).app N ≪≫
      ((Scheme.Modules.pullbackComp (pullback.snd f tB) bB).app N).symm ≪≫
      (Scheme.Modules.pullback (pullback.snd f tB)).mapIso ν ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso (pullback.snd f tB)

  let σ : SB ≅ SΛ :=
    Scheme.Modules.pullbackTensorObjIso (sliceAt f xB) (mumfordBundle f L M) _ ≪≫ whiskerLeftIso SΛ τ ≪≫ ρ_ SΛ
  have e2 : Nonempty (SΛ ≅ 𝟙_ _) ↔ Nonempty (SB ≅ 𝟙_ _) :=
    ⟨fun ⟨e⟩ => ⟨σ ≪≫ e⟩, fun ⟨e⟩ => ⟨σ.symm ≪≫ e⟩⟩

  have hcond : pullback.fst π spB ≫ pullback.snd f tR = pullback.snd π spB ≫ spB := pullback.condition
  have hw1 : (pullback.fst π spB ≫ pullback.fst f tR) ≫ f = pullback.snd π spB ≫ tB := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hcond, Category.assoc]
  let p : pullback π spB ⟶ pullback f tB := pullback.lift (pullback.fst π spB ≫ pullback.fst f tR) (pullback.snd π spB) hw1
  have hp1 : p ≫ pullback.fst f tB = pullback.fst π spB ≫ pullback.fst f tR := pullback.lift_fst _ _ _
  have hp2 : p ≫ pullback.snd f tB = pullback.snd π spB := pullback.lift_snd _ _ _
  have hp : p ≫ sliceAt f xB = pullback.fst π spB ≫ sliceAt f xR := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, sliceAt_fst, sliceAt_fst, hp1]
    · rw [Category.assoc, Category.assoc, sliceAt_snd, sliceAt_snd, ← Category.assoc, hp2,
        ← Category.assoc (pullback.fst π spB), hcond, Category.assoc]
  have hw2 : pullback.fst f tB ≫ f = (pullback.snd f tB ≫ spB) ≫ tR := by
    rw [pullback.condition, Category.assoc]
  let q1 : pullback f tB ⟶ pullback f tR := pullback.lift (pullback.fst f tB) (pullback.snd f tB ≫ spB) hw2
  have hq11 : q1 ≫ pullback.fst f tR = pullback.fst f tB := pullback.lift_fst _ _ _
  have hq12 : q1 ≫ pullback.snd f tR = pullback.snd f tB ≫ spB := pullback.lift_snd _ _ _
  let q : pullback f tB ⟶ pullback π spB := pullback.lift q1 (pullback.snd f tB) hq12
  have hq1 : q ≫ pullback.fst π spB = q1 := pullback.lift_fst _ _ _
  have hq : q ≫ (pullback.fst π spB ≫ sliceAt f xR) = sliceAt f xB := by
    apply pullback.hom_ext
    · rw [sliceAt_fst, Category.assoc, Category.assoc, sliceAt_fst, ← Category.assoc, hq1, hq11]
    · rw [sliceAt_snd, Category.assoc, Category.assoc, sliceAt_snd, ← Category.assoc, hq1, ← Category.assoc, hq12,
        Category.assoc]
  have e3 : Nonempty (SB ≅ 𝟙_ _) ↔ Nonempty (FB ≅ 𝟙_ _) := by
    constructor
    · rintro ⟨e⟩
      exact ⟨(Scheme.Modules.pullbackComp (pullback.fst π spB) (sliceAt f xR)).app F' ≪≫
        (Scheme.Modules.pullbackCongr hp.symm).app F' ≪≫
        ((Scheme.Modules.pullbackComp p (sliceAt f xB)).app F').symm ≪≫
        (Scheme.Modules.pullback p).mapIso e ≪≫
        Scheme.Modules.pullbackTensorUnitObjIso p⟩
    · rintro ⟨e⟩
      exact ⟨(Scheme.Modules.pullbackCongr hq.symm).app F' ≪≫
        ((Scheme.Modules.pullbackComp q (pullback.fst π spB ≫ sliceAt f xR)).app F').symm ≪≫
        (Scheme.Modules.pullback q).mapIso
          (((Scheme.Modules.pullbackComp (pullback.fst π spB) (sliceAt f xR)).app F').symm ≪≫ e) ≪≫
        Scheme.Modules.pullbackTensorUnitObjIso q⟩
  exact e1.trans (e2.trans e3)

end SeesawMain

namespace SeesawMain

theorem surjective_transition {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R))
    (J I : Ideal R) (hJI : J ≤ I)
    (hfac : Scheme.TwoAffineOpenCover.specMap R (R ⧸ I) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)) ≫ Scheme.TwoAffineOpenCover.specMap R (R ⧸ J))
    (hsub : Subsingleton ↥(Spec (CommRingCat.of (R ⧸ J)))) (hne : Nonempty ↥(Spec (CommRingCat.of (R ⧸ I))))
    (w : pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ π =
      (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) ≫
        Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) :
    Function.Surjective (pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
      (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) w).base := by
  set g := pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
      (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) w with hg
  have hg1 : g ≫ pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) =
      pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) := pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) =
      pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)) := pullback.lift_snd _ _ _
  have s : IsPullback (g ≫ pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
      (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I))) π
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)) ≫ Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) := by
    rw [hg1, ← hfac]
    exact IsPullback.of_hasPullback _ _
  have hsq : IsPullback g (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
      (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J))) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) :=
    IsPullback.of_right s hg2 (IsPullback.of_hasPullback _ _)
  haveI := hsub
  haveI := hne
  haveI : Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) := inferInstance
  have : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip inferInstance
  exact g.surjective

theorem scalars_lift (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (R : Type) [CommRing R] (bR : Spec (CommRingCat.of R) ⟶ A)
    (J I : Ideal R) (hJI : J ≤ I)
    (w : pullback.fst (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ pullback.snd f (bR ≫ f) =
      (pullback.snd (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) ≫
        Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) :
    ∀ r : Γ(pullback (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)), ⊤),
      ∃ r' : Γ(pullback (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)), ⊤),
        (pullback.lift (pullback.fst (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
          (pullback.snd (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)))
          w).appTop r' = r := by
  let π := pullback.snd f (bR ≫ f)
  let spk := Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)
  let spB := Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)
  set g := pullback.lift (pullback.fst π spk) (pullback.snd π spk ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))) w with hg
  have hg2 : g ≫ pullback.snd π spB = pullback.snd π spk ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)) := pullback.lift_snd _ _ _

  let φ : CommRingCat.of K ⟶ CommRingCat.of (R ⧸ I) := Spec.preimage (spk ≫ (bR ≫ f))
  have hφ : Spec.map (CommRingCat.ofHom φ.hom) = spk ≫ (bR ≫ f) := by
    rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage _
  have hsq : IsPullback (pullback.fst π spk ≫ pullback.fst f (bR ≫ f)) (pullback.snd π spk) f
      (Spec.map (CommRingCat.ofHom φ.hom)) := by
    rw [hφ]
    exact IsPullback.paste_horiz (IsPullback.of_hasPullback π spk) (IsPullback.of_hasPullback f (bR ≫ f))
  have hbij := hA.bijective_specIso_inv_comp_appTop_of_isPullback φ.hom (pullback.snd π spk)
    (pullback.fst π spk ≫ pullback.fst f (bR ≫ f)) hsq
  intro r
  obtain ⟨a, ha⟩ := hbij.2 r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.factor_surjective hJI a
  refine ⟨(pullback.snd π spB).appTop ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv b), ?_⟩
  rw [← ha]
  have key := congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv b))
    (congrArg Scheme.Hom.appTop hg2)
  have key' : (g.appTop).hom (((pullback.snd π spB).appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv).hom b)) =
      ((pullback.snd π spk).appTop).hom (((Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv).hom b)) := key
  have hn := congrArg (fun ψ => ψ.hom b) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.factor hJI)))
  have hn' : ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv).hom (Ideal.Quotient.factor hJI b) =
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI))).appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv).hom b) := hn
  change (g.appTop).hom (((pullback.snd π spB).appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv).hom b)) =
    ((pullback.snd π spk).appTop).hom (((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv).hom (Ideal.Quotient.factor hJI b))
  rw [key', hn']

theorem isInvertible_pullback_sliceAt_mumfordBundle_tensor {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    (L : RelativeGroupLaw S f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)} (x : SchemeHomOver t f) {Y : Scheme.{0}} (h : Y ⟶ pullback f t) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback (sliceAt f x)).obj
      (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N))) := by
  refine Scheme.Modules.IsInvertible.pullback _ (Scheme.Modules.IsInvertible.pullback _ ?_)
  refine Scheme.Modules.IsInvertible.tensor_monoidalV2 ?_ (hN.pullback _)
  unfold mumfordBundle
  exact (hM.pullback _).tensor_monoidalV2
    (((Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1.pullback _).tensor_monoidalV2
      ((Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1.pullback _))

theorem specMap_quot {R : Type} [CommRing R] (J : Ideal R) :
    Scheme.TwoAffineOpenCover.specMap R (R ⧸ J) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  show Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) = _
  rw [Ideal.Quotient.algebraMap_eq]

end SeesawMain

open SeesawMain in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (y : A) (hy : y ∈ Set.range κ.base)
    (J' : Ideal (A.presheaf.stalk y)) (hJ' : J' ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk y))
    (hJ'N : ∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk y) ^ n ≤ J') :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI X := pullback f tR
    letI π : X ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : X.Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI B : Type := R ⧸ J'
    letI kk : Type := R ⧸ IsLocalRing.maximalIdeal R
    letI XB := pullback π (Scheme.TwoAffineOpenCover.specMap R B)
    letI Xk := pullback π (Scheme.TwoAffineOpenCover.specMap R kk)
    letI FB : XB.Modules := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR
    letI Fk : Xk.Modules := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))).obj FR
    letI u : B →+* kk := Ideal.Quotient.factor hJ'
    letI hfac : Scheme.TwoAffineOpenCover.specMap R kk =
        Spec.map (CommRingCat.ofHom u) ≫ Scheme.TwoAffineOpenCover.specMap R B := by
      rw [Scheme.TwoAffineOpenCover.specMap, Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    letI g : Xk ⟶ XB := pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))
        (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk) ≫ Spec.map (CommRingCat.ofHom u))
        (by rw [pullback.condition, Category.assoc, ← hfac])
    letI e : (Scheme.Modules.pullback g).obj FB ≅ Fk :=
      (Scheme.Modules.pullbackComp g (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).app FR ≪≫
        (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app FR
    (∀ sk : 𝟙_ Xk.Modules ⟶ Fk, ∃ s : 𝟙_ XB.Modules ⟶ FB, Scheme.Modules.pullbackSection g s ≫ e.hom = sk) ↔
      ∃ t : Spec (CommRingCat.of B) ⟶ KM, t ≫ κ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) ≫ A.fromSpecStalk y := by
  obtain ⟨y', rfl⟩ := hy
  haveI : IsClosedImmersion κ := hκ

  have iB : IsLocalRing ((A.presheaf.stalk (κ.base y')) ⧸ J') := SeesawGeo.isLocalRing_quotient J' hJ'
  have ik : IsLocalRing ((A.presheaf.stalk (κ.base y')) ⧸ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) :=
    SeesawGeo.isLocalRing_quotient _ le_rfl
  have isub : Subsingleton (PrimeSpectrum ((A.presheaf.stalk (κ.base y')) ⧸ J')) :=
    SeesawGeo.subsingleton_primeSpectrum_quotient J' hJ' hJ'N
  have ine : Nonempty (PrimeSpectrum ((A.presheaf.stalk (κ.base y')) ⧸ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')))) :=
    inferInstance

  have hB := trivLink K f L M hM κ hK N hN (↥(A.presheaf.stalk (κ.base y'))) (A.fromSpecStalk (κ.base y')) J' iB
  have hk := trivLink K f L M hM κ hK N hN (↥(A.presheaf.stalk (κ.base y'))) (A.fromSpecStalk (κ.base y'))
    (IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) ik

  have hker : RingHom.ker (κ.stalkMap y').hom ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')) :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have hfk := (IsClosedImmersion.exists_comp_eq_specMap_comp_fromSpecStalk_iff_ker_stalkMap_le κ y' _).mpr hker
  rw [← specMap_quot] at hfk
  have hkk := hk.mp hfk

  have hfac : Scheme.TwoAffineOpenCover.specMap (↥(A.presheaf.stalk (κ.base y')))
        ((A.presheaf.stalk (κ.base y')) ⧸ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJ')) ≫
        Scheme.TwoAffineOpenCover.specMap (↥(A.presheaf.stalk (κ.base y'))) ((A.presheaf.stalk (κ.base y')) ⧸ J') := by
    simp only [Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  refine Iff.trans (SeesawUnit.forall_exists_iff_nonempty_iso _ ?_ _ ?_ _ _ hkk ?_) ?_
  · exact surjective_transition (R := ↥(A.presheaf.stalk (κ.base y'))) _ J' _ hJ' hfac isub ine _
  · exact isInvertible_pullback_sliceAt_mumfordBundle_tensor f L M hM N hN _ _
  · exact scalars_lift K f hA (↥(A.presheaf.stalk (κ.base y'))) (A.fromSpecStalk (κ.base y')) J' _ hJ' _
  · rw [← specMap_quot]
    exact hB.symm
end S_AlgebraicGeometry_Polarisation_forall_exists_pullbackSection_eq_iff_exists_comp_eq_of_mem_range
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd
attribute [-simp] NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.forall_exists_pullbackSection_eq_iff_exists_comp_eq_of_mem_range
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (y : A) (hy : y ∈ Set.range κ.base)
    (J' : Ideal (A.presheaf.stalk y)) (hJ' : J' ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk y))
    (hJ'N : ∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk y) ^ n ≤ J') :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI X := pullback f tR
    letI π : X ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : X.Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI B : Type := R ⧸ J'
    letI kk : Type := R ⧸ IsLocalRing.maximalIdeal R
    letI XB := pullback π (Scheme.TwoAffineOpenCover.specMap R B)
    letI Xk := pullback π (Scheme.TwoAffineOpenCover.specMap R kk)
    letI FB : XB.Modules := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR
    letI Fk : Xk.Modules := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))).obj FR
    letI u : B →+* kk := Ideal.Quotient.factor hJ'
    letI hfac : Scheme.TwoAffineOpenCover.specMap R kk =
        Spec.map (CommRingCat.ofHom u) ≫ Scheme.TwoAffineOpenCover.specMap R B := by
      rw [Scheme.TwoAffineOpenCover.specMap, Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    letI g : Xk ⟶ XB := pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))
        (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk) ≫ Spec.map (CommRingCat.ofHom u))
        (by rw [pullback.condition, Category.assoc, ← hfac])
    letI e : (Scheme.Modules.pullback g).obj FB ≅ Fk :=
      (Scheme.Modules.pullbackComp g (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).app FR ≪≫
        (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app FR
    (∀ sk : 𝟙_ Xk.Modules ⟶ Fk, ∃ s : 𝟙_ XB.Modules ⟶ FB, Scheme.Modules.pullbackSection g s ≫ e.hom = sk) ↔
      ∃ t : Spec (CommRingCat.of B) ⟶ KM, t ≫ κ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) ≫ A.fromSpecStalk y := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_forall_exists_pullbackSection_eq_iff_exists_comp_eq_of_mem_range.solution
end
