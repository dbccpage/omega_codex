import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.TrivialityLocusIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensorBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.IsomorphismOnCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

namespace SeesawGeneralBase

section Notation

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))

abbrev XB (B : Type u) [CommRing B] [Algebra A B] : Scheme.{u} := Limits.pullback c (specMap A B)

abbrev fB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ X := Limits.pullback.fst c (specMap A B)

abbrev sB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ Spec (.of B) := Limits.pullback.snd c (specMap A B)

abbrev NB (N : X.Modules) (B : Type u) [CommRing B] [Algebra A B] : (XB c B).Modules :=
  (Scheme.Modules.pullback (fB c B)).obj N

end Notation

section ModuleLemmas

variable {Y : Scheme.{u}}

lemma app_map {N N' : Y.Modules} (φ : N ⟶ N') {W W' : Y.Opens} (i : W' ⟶ W) (n : Γ(N, W)) :
    φ.app W' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app W n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

lemma inv_app_hom_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N, W)) :
    e.inv.app W (e.hom.app W n) = n := by
  change (e.hom.app W ≫ e.inv.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl

lemma hom_app_inv_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N', W)) :
    e.hom.app W (e.inv.app W n) = n := by
  change (e.inv.app W ≫ e.hom.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

def isoUnitOfPullbackIsoUnit {Y' : Scheme.{u}} (θ : Y' ≅ Y) (M : Y.Modules)
    (e : (Scheme.Modules.pullback θ.hom).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    M ≅ SheafOfModules.unit Y.ringCatSheaf :=
  ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr θ.inv_hom_id.symm ≪≫
      (Scheme.Modules.pullbackComp θ.inv θ.hom).symm).app M ≪≫
    (Scheme.Modules.pullback θ.inv).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso θ.inv

def isoUnitOfFac {Y' Y'' : Scheme.{u}} (l : Y'' ⟶ Y') (ι : Y' ⟶ Y) (g : Y'' ⟶ Y) (h : l ≫ ι = g)
    (M : Y.Modules) (e : (Scheme.Modules.pullback ι).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit Y''.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ ((Scheme.Modules.pullbackComp l ι).app M).symm ≪≫
    (Scheme.Modules.pullback l).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso l

end ModuleLemmas

section Tower

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
variable (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

theorem specMap_comp : specMap B C ≫ specMap A B = specMap A C := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A B C]

abbrev XBC : Scheme.{u} := Limits.pullback (sB c B) (specMap B C)

def θ : XBC c B C ≅ XB c C :=
  pullbackLeftPullbackSndIso c (specMap A B) (specMap B C) ≪≫ pullback.congrHom rfl (specMap_comp B C)

@[reassoc]
theorem θ_hom_fst : (θ c B C).hom ≫ fB c C = Limits.pullback.fst _ _ ≫ fB c B := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_fst]

@[reassoc]
theorem θ_hom_snd : (θ c B C).hom ≫ sB c C = Limits.pullback.snd _ _ := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

theorem snd_eq : Limits.pullback.snd (sB c B) (specMap B C) = (θ c B C).hom ≫ sB c C := (θ_hom_snd c B C).symm

def μ (N : X.Modules) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      (Scheme.Modules.pullback (θ c B C).hom).obj (NB c N C) :=
  (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr (θ_hom_fst c B C).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ _).app N).symm

def isoUnitOfIsoUnit (N : X.Modules)
    (e : (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf) :
    NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf :=
  isoUnitOfPullbackIsoUnit (θ c B C) (NB c N C) ((μ c B C N).symm ≪≫ e)

def isoUnitOfIsoUnit' (N : X.Modules) (e : NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf :=
  μ c B C N ≪≫ (Scheme.Modules.pullback (θ c B C).hom).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

end Tower

section LIO

variable {X X' T T' : Scheme.{u}}

abbrev LIO (q : X ⟶ T) (M : X.Modules) : Prop :=
  Scheme.Modules.LocallyIsoOver q M (SheafOfModules.unit X.ringCatSheaf)

theorem locallyIsoOver_of_iso {q : X ⟶ T} {M M' : X.Modules} (e : M ≅ M') (h : LIO q M) : LIO q M' :=
  (Scheme.Modules.LocallyIsoOver.of_iso q e.symm).trans h

def restrictIsoOfMapsTo (g : X' ⟶ X) (M : X.Modules) (V : X.Opens) (W : X'.Opens)
    (hWV : ∀ x : X', x ∈ W → g x ∈ V)
    (e : (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj (SheafOfModules.unit X.ringCatSheaf)) :
    (Scheme.Modules.pullback W.ι).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback W.ι).obj (SheafOfModules.unit X'.ringCatSheaf) :=
  have hrange : Set.range (W.ι ≫ g) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hWV _ x.2
  let l := IsOpenImmersion.lift V.ι (W.ι ≫ g) hrange
  (Scheme.Modules.pullbackComp W.ι g).app M ≪≫
    isoUnitOfFac l V.ι (W.ι ≫ g) (IsOpenImmersion.lift_fac _ _ _) M (e ≪≫ Scheme.Modules.pullbackUnitIso V.ι) ≪≫
      (Scheme.Modules.pullbackUnitIso W.ι).symm

theorem locallyIsoOver_precomp (q : X ⟶ T) (g : X' ⟶ X) (M : X.Modules) (h : LIO q M) : LIO (g ≫ q) ((Scheme.Modules.pullback g).obj M) := by
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
  refine ⟨U, hτ, ⟨restrictIsoOfMapsTo g M (q ⁻¹ᵁ U) ((g ≫ q) ⁻¹ᵁ U) (fun x hx => ?_) e⟩⟩
  change (g ≫ q) x ∈ U at hx
  rwa [Scheme.Hom.comp_apply] at hx

theorem locallyIsoOver_baseChange (q : X ⟶ T) (z : T' ⟶ T) (M : X.Modules) (h : LIO q M) :
    LIO (Limits.pullback.snd q z) ((Scheme.Modules.pullback (Limits.pullback.fst q z)).obj M) := by
  intro τ'
  obtain ⟨U, hτ, ⟨e⟩⟩ := h (z τ')
  refine ⟨z ⁻¹ᵁ U, hτ, ⟨restrictIsoOfMapsTo _ M (q ⁻¹ᵁ U) _ (fun x hx => ?_) e⟩⟩
  change (Limits.pullback.snd q z) x ∈ z ⁻¹ᵁ U at hx
  change q (Limits.pullback.fst q z x) ∈ U
  rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
  exact hx

theorem exists_iso_of_openImmersion (q : X ⟶ T) (q' : X' ⟶ T') (j : X' ⟶ X) (i : T' ⟶ T)
    [IsOpenImmersion j] [IsOpenImmersion i] (hsq : j ≫ q = q' ≫ i)
    (hsurj : ∀ x : X, q x ∈ Set.range i → x ∈ Set.range j)
    (M : X.Modules) (h : LIO q' ((Scheme.Modules.pullback j).obj M)) (τ' : T') :
    ∃ U : T.Opens, i τ' ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M ≅
        (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  obtain ⟨U', hτ', ⟨e'⟩⟩ := h τ'
  refine ⟨i ''ᵁ U', ⟨τ', hτ', rfl⟩, ⟨?_⟩⟩

  have hrange : Set.range ((q' ⁻¹ᵁ U').ι ≫ j) = Set.range (q ⁻¹ᵁ (i ''ᵁ U')).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      change q (j x') ∈ i ''ᵁ U'
      rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
      exact ⟨q' x', hx', rfl⟩
    · rintro ⟨τ'', hτ'', hx⟩
      obtain ⟨x', rfl⟩ := hsurj x ⟨τ'', hx⟩
      refine ⟨x', ?_, rfl⟩
      change q' x' ∈ U'
      have h1 : i (q' x') = i τ'' := by
        rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]; exact hx.symm
      rw [i.isOpenEmbedding.injective h1]
      exact hτ''
  let ν := IsOpenImmersion.isoOfRangeEq ((q' ⁻¹ᵁ U').ι ≫ j) (q ⁻¹ᵁ (i ''ᵁ U')).ι hrange
  have hfac : ν.inv ≫ ((q' ⁻¹ᵁ U').ι ≫ j) = (q ⁻¹ᵁ (i ''ᵁ U')).ι := by
    rw [Iso.inv_comp_eq, IsOpenImmersion.isoOfRangeEq_hom_fac]
  exact isoUnitOfFac ν.inv ((q' ⁻¹ᵁ U').ι ≫ j) _ hfac M
      (((Scheme.Modules.pullbackComp (q' ⁻¹ᵁ U').ι j).app M).symm ≪≫ e' ≪≫ Scheme.Modules.pullbackUnitIso _) ≪≫
    (Scheme.Modules.pullbackUnitIso _).symm

end LIO

section FT

variable {XT T : Scheme.{u}} (p : XT ⟶ T) (N : XT.Modules)

abbrev F {T' : Scheme.{u}} (ψ : T' ⟶ T) : Prop :=
  LIO (Limits.pullback.snd p ψ) ((Scheme.Modules.pullback (Limits.pullback.fst p ψ)).obj N)

theorem F_comp {T' T'' : Scheme.{u}} (ψ : T' ⟶ T) (z : T'' ⟶ T') (h : F p N ψ) : F p N (z ≫ ψ) := by
  have h1 := locallyIsoOver_baseChange (Limits.pullback.snd p ψ) z _ h
  let π := pullbackLeftPullbackSndIso p ψ z
  have h2 := locallyIsoOver_precomp _ π.inv _ h1
  have hsnd : π.inv ≫ Limits.pullback.snd (Limits.pullback.snd p ψ) z = Limits.pullback.snd p (z ≫ ψ) := by
    rw [Iso.inv_comp_eq, pullbackLeftPullbackSndIso_hom_snd]
  rw [hsnd] at h2
  refine locallyIsoOver_of_iso ?_ h2
  have hfst : π.inv ≫ Limits.pullback.fst (Limits.pullback.snd p ψ) z ≫ Limits.pullback.fst p ψ =
      Limits.pullback.fst p (z ≫ ψ) := pullbackLeftPullbackSndIso_inv_fst p ψ z
  exact (Scheme.Modules.pullback π.inv).mapIso ((Scheme.Modules.pullbackComp _ _).app N) ≪≫
    (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr hfst).app N

theorem F_of_openCover {T' : Scheme.{u}} (ψ : T' ⟶ T) (𝒰 : T'.OpenCover) (h : ∀ i, F p N (𝒰.f i ≫ ψ)) :
    F p N ψ := by
  intro τ'
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq τ'
  let π := pullbackLeftPullbackSndIso p ψ (𝒰.f i)
  let fst' := Limits.pullback.fst (Limits.pullback.snd p ψ) (𝒰.f i)
  let j : Limits.pullback p (𝒰.f i ≫ ψ) ⟶ Limits.pullback p ψ := π.inv ≫ fst'
  have hsnd : π.inv ≫ Limits.pullback.snd (Limits.pullback.snd p ψ) (𝒰.f i) = Limits.pullback.snd p (𝒰.f i ≫ ψ) := by
    rw [Iso.inv_comp_eq, pullbackLeftPullbackSndIso_hom_snd]
  have hsq : j ≫ Limits.pullback.snd p ψ = Limits.pullback.snd p (𝒰.f i ≫ ψ) ≫ 𝒰.f i := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsurj : ∀ x : ↑(Limits.pullback p ψ), Limits.pullback.snd p ψ x ∈ Set.range (𝒰.f i) → x ∈ Set.range j := by
    intro x hx
    have hx' : x ∈ Set.range fst' := by rw [Scheme.Pullback.range_fst]; exact hx
    obtain ⟨w, rfl⟩ := hx'
    exact ⟨π.hom w, by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]⟩
  have hj : LIO (Limits.pullback.snd p (𝒰.f i ≫ ψ))
      ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback (Limits.pullback.fst p ψ)).obj N)) := by
    refine locallyIsoOver_of_iso ?_ (h i)
    have hfst : π.inv ≫ fst' ≫ Limits.pullback.fst p ψ = Limits.pullback.fst p (𝒰.f i ≫ ψ) :=
      pullbackLeftPullbackSndIso_inv_fst p ψ (𝒰.f i)
    exact ((Scheme.Modules.pullbackCongr hfst).app N).symm ≪≫ ((Scheme.Modules.pullbackComp π.inv _).app N).symm ≪≫
      (Scheme.Modules.pullback π.inv).mapIso ((Scheme.Modules.pullbackComp fst' _).app N).symm ≪≫
      (Scheme.Modules.pullbackComp π.inv fst').app _
  obtain ⟨U, hU, hiso⟩ := exists_iso_of_openImmersion (Limits.pullback.snd p ψ) _ j (𝒰.f i) hsq hsurj _ hj y
  exact ⟨U, hU, hiso⟩

end FT

section Factor

variable {A : Type u} [CommRing A]

theorem exists_fac_iff (I : Ideal A) {T' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) :
    (∃ z : T' ⟶ Spec (.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) = ψ) ↔
      ∀ a ∈ I, ψ.appTop ((Scheme.ΓSpecIso (.of A)).inv a) = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ a ha
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change z.appTop (((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I)))).appTop) a) = 0
    rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change z.appTop ((Scheme.ΓSpecIso (.of (A ⧸ I))).inv (Ideal.Quotient.mk I a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  · intro hkill
    let φ : A →+* Γ(T', ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ ψ.appTop).hom
    let φ' : A ⧸ I →+* Γ(T', ⊤) := Ideal.Quotient.lift I φ hkill
    refine ⟨T'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ'), ?_⟩
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.lift_comp_mk]
    change T'.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ ψ.appTop) = ψ
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

theorem appTop_ΓSpecIso_inv {B : Type u} [CommRing B] (φ : A →+* B) (a : A) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of B)).inv (φ a) := by
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) a = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

end Factor

section Charts

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N : (Limits.pullback c t).Modules)

theorem fromSpec_eq (U : T.affineOpens) :
    letI := algebraOfHom t U
    U.2.fromSpec ≫ t = specMap R Γ(T, U) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) U.2 (le_top : (U : T.Opens) ≤ t ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

def mU (U : T.affineOpens) : letI := algebraOfHom t U; XB c Γ(T, U) ⟶ Limits.pullback c t :=
  letI := algebraOfHom t U
  pullback.map c (specMap R Γ(T, U)) c t (𝟙 X) U.2.fromSpec (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, fromSpec_eq])

theorem mU_fst (U : T.affineOpens) :
    letI := algebraOfHom t U
    mU c t U ≫ Limits.pullback.fst c t = fB c Γ(T, U) := by
  letI := algebraOfHom t U
  rw [mU, fB, pullback.lift_fst, Category.comp_id]

theorem mU_snd (U : T.affineOpens) :
    letI := algebraOfHom t U
    mU c t U ≫ Limits.pullback.snd c t = sB c Γ(T, U) ≫ U.2.fromSpec := by
  letI := algebraOfHom t U
  rw [mU, sB, pullback.lift_snd]

variable (U : T.affineOpens) {T' : Scheme.{u}}

def πU (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    Limits.pullback (sB c Γ(T, U)) ψ' ≅ Limits.pullback (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) :=
  letI := algebraOfHom t U
  pullbackLeftPullbackSndIso c (specMap R Γ(T, U)) ψ' ≪≫
    pullback.congrHom rfl (by rw [Category.assoc, fromSpec_eq]) ≪≫
      (pullbackLeftPullbackSndIso c t (ψ' ≫ U.2.fromSpec)).symm

theorem πU_hom_snd (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    (πU c t U ψ').hom ≫ Limits.pullback.snd (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) =
      Limits.pullback.snd (sB c Γ(T, U)) ψ' := by
  letI := algebraOfHom t U
  change ((pullbackLeftPullbackSndIso c (specMap R Γ(T, U)) ψ').hom ≫ (pullback.congrHom rfl _).hom ≫
    (pullbackLeftPullbackSndIso c t (ψ' ≫ U.2.fromSpec)).inv) ≫ _ = _
  have h2 : (pullbackLeftPullbackSndIso c t (ψ' ≫ U.2.fromSpec)).inv ≫
      Limits.pullback.snd (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) = Limits.pullback.snd c _ := by
    rw [Iso.inv_comp_eq, pullbackLeftPullbackSndIso_hom_snd]
  rw [Category.assoc, Category.assoc, h2, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

theorem πU_hom_fst (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    (πU c t U ψ').hom ≫ Limits.pullback.fst (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) =
      Limits.pullback.fst (sB c Γ(T, U)) ψ' ≫ mU c t U := by
  letI := algebraOfHom t U
  apply pullback.hom_ext
  · have e1 : (pullbackLeftPullbackSndIso c t (ψ' ≫ U.2.fromSpec)).inv ≫
        Limits.pullback.fst (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) ≫ Limits.pullback.fst c t =
          Limits.pullback.fst c _ := pullbackLeftPullbackSndIso_inv_fst _ _ _
    have e2 : (pullback.congrHom rfl (by rw [Category.assoc, fromSpec_eq]) :
        Limits.pullback c (ψ' ≫ specMap R Γ(T, U)) ≅ Limits.pullback c ((ψ' ≫ U.2.fromSpec) ≫ t)).hom ≫
          Limits.pullback.fst c _ = Limits.pullback.fst c _ := by
      rw [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
    change ((pullbackLeftPullbackSndIso c (specMap R Γ(T, U)) ψ').hom ≫ (pullback.congrHom rfl _).hom ≫
      (pullbackLeftPullbackSndIso c t (ψ' ≫ U.2.fromSpec)).inv) ≫ _ ≫ _ = _
    simp only [Category.assoc]
    rw [e1, e2, pullbackLeftPullbackSndIso_hom_fst, mU_fst]
  · rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc, πU_hom_snd, mU_snd,
      Limits.pullback.condition_assoc]

theorem πU_inv_snd (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    (πU c t U ψ').inv ≫ Limits.pullback.snd (sB c Γ(T, U)) ψ' =
      Limits.pullback.snd (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec) := by
  rw [Iso.inv_comp_eq, πU_hom_snd]

def eU (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c Γ(T, U)) ψ')).obj ((Scheme.Modules.pullback (mU c t U)).obj N) ≅
      (Scheme.Modules.pullback (πU c t U ψ').hom).obj
        ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) (ψ' ≫ U.2.fromSpec))).obj N) :=
  (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr (πU_hom_fst c t U ψ').symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ _).app N).symm

theorem F_chart_iff (ψ' : T' ⟶ Spec (.of Γ(T, U))) :
    letI := algebraOfHom t U
    F (Limits.pullback.snd c t) N (ψ' ≫ U.2.fromSpec) ↔
      LIO (Limits.pullback.snd (sB c Γ(T, U)) ψ')
        ((Scheme.Modules.pullback (Limits.pullback.fst (sB c Γ(T, U)) ψ')).obj
          ((Scheme.Modules.pullback (mU c t U)).obj N)) := by
  letI := algebraOfHom t U
  constructor
  · intro h
    have h1 := locallyIsoOver_precomp _ (πU c t U ψ').hom _ h
    rw [πU_hom_snd] at h1
    exact locallyIsoOver_of_iso (eU c t N U ψ').symm h1
  · intro h
    have h1 := locallyIsoOver_precomp _ (πU c t U ψ').inv _ h
    rw [πU_inv_snd] at h1
    refine locallyIsoOver_of_iso ?_ h1
    exact (Scheme.Modules.pullback (πU c t U ψ').inv).mapIso (eU c t N U ψ') ≪≫
      (Scheme.Modules.pullbackComp (πU c t U ψ').inv (πU c t U ψ').hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr (πU c t U ψ').inv_hom_id).app _ ≪≫ (Scheme.Modules.pullbackId _).app _

end Charts

section KI

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N InvariantUnderN : (Limits.pullback c t).Modules)

theorem bijective_unit_app {Y Y' : Scheme.{u}} (e : Y' ≅ Y) (M : Y.Modules) :
    Function.Bijective (((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M).app ⊤) := by
  let E : Y.Modules ≌ Y'.Modules := CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom)
    (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr e.inv_hom_id.symm ≪≫
        (Scheme.Modules.pullbackComp e.inv e.hom).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫ Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫
        Scheme.Modules.pullbackId Y')
  haveI : (Scheme.Modules.pullback e.hom).IsEquivalence := E.isEquivalence_functor
  haveI := (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit_isIso_of_L_fully_faithful
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M) := inferInstance
  exact ConcreteCategory.bijective_of_isIso _

theorem exists_ne_zero_iff {Y Y' : Scheme.{u}} (e : Y' ≅ Y) (M : Y.Modules) :
    (∃ s : Γ(M, ⊤), s ≠ 0) ↔ ∃ s : Γ((Scheme.Modules.pullback e.hom).obj M, ⊤), s ≠ 0 := by
  have hb := bijective_unit_app e M
  set u := ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app M).app ⊤
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(show Γ((Scheme.Modules.pullback e.hom).obj M, ⊤) from u s), fun h0 => hs (hb.1 ?_)⟩
    exact h0.trans (map_zero (ConcreteCategory.hom u)).symm
  · rintro ⟨s, hs⟩
    obtain ⟨s', hs'⟩ := hb.2 s
    refine ⟨s', fun h0 => hs ?_⟩
    rw [← hs', h0]
    exact map_zero (ConcreteCategory.hom u)

theorem exists_ne_zero_of_iso {Y : Scheme.{u}} {M M' : Y.Modules} (e : M ≅ M') (h : ∃ s : Γ(M, ⊤), s ≠ 0) :
    ∃ s : Γ(M', ⊤), s ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨e.hom.app ⊤ s, fun h0 => hs ?_⟩
  have := inv_app_hom_app e ⊤ s
  rw [← this, h0, map_zero]

def KI (U : T.affineOpens) (I : Ideal Γ(T, U)) : Prop :=
  ∀ ⦃T' : Scheme.{u}⦄ (ψ' : T' ⟶ Spec (.of Γ(T, U))),
    F (Limits.pullback.snd c t) N (ψ' ≫ U.2.fromSpec) ↔ ∀ a ∈ I, ψ'.appTop ((Scheme.ΓSpecIso (.of Γ(T, U))).inv a) = 0

variable [IsLocallyNoetherian T] [IsProper c] [Flat c]
variable (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
  Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
variable (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
variable (exists_place_above₆ : ∀ (K : Type u) [Field K] (k : Spec (.of K) ⟶ T),
  (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0) →
  (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s' ≠ 0) →
    Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
      SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
variable (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
  Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
    Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf))
include hH0 hN hInvariantUnderN exists_place_above₆ hinv

theorem exists_locusIdeal (U : T.affineOpens) : ∃ I : Ideal Γ(T, U), KI c t N U I := by
  letI := algebraOfHom t U
  haveI : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian U
  let c' : XB c Γ(T, U) ⟶ Spec (.of Γ(T, U)) := sB c Γ(T, U)
  let N' : (XB c Γ(T, U)).Modules := (Scheme.Modules.pullback (mU c t U)).obj N
  let Ninv' : (XB c Γ(T, U)).Modules := (Scheme.Modules.pullback (mU c t U)).obj InvariantUnderN

  have hH0' : ∀ (B : Type u) [CommRing B] [Algebra Γ(T, U) B],
      Function.Bijective (Limits.pullback.snd c' (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) B)))).appTop := by
    intro B _ _
    letI : Algebra R B := ((algebraMap Γ(T, U) B).comp (algebraMap R Γ(T, U))).toAlgebra
    haveI : IsScalarTower R Γ(T, U) B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h1 : Limits.pullback.snd c' (specMap Γ(T, U) B) = (θ c Γ(T, U) B).hom ≫ sB c B := (θ_hom_snd c Γ(T, U) B).symm
    change Function.Bijective (Limits.pullback.snd c' (specMap Γ(T, U) B)).appTop
    rw [h1, Scheme.Hom.comp_appTop]
    haveI : IsIso ((θ c Γ(T, U) B).hom.app ⊤) := inferInstance
    exact (ConcreteCategory.bijective_of_isIso ((θ c Γ(T, U) B).hom.app ⊤)).comp (hH0 B)
  have hinv' : ∀ (Y : Scheme.{u}) (g : Y ⟶ XB c Γ(T, U)),
      Nonempty ((Scheme.Modules.pullback g).obj N' ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj Ninv' ≅ SheafOfModules.unit Y.ringCatSheaf) := by
    intro Y g ⟨e⟩
    obtain ⟨e'⟩ := hinv Y (g ≫ mU c t U) ⟨((Scheme.Modules.pullbackComp _ _).app N).symm ≪≫ e⟩
    exact ⟨(Scheme.Modules.pullbackComp _ _).app InvariantUnderN ≪≫ e'⟩
  have hfib' : ∀ (K : Type u) [Field K] [Algebra Γ(T, U) K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c' (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) K))))).obj N', ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c' (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) K))))).obj Ninv', ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c' (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) K))))).obj N' ≅
          SheafOfModules.unit (Limits.pullback c' (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, U) K)))).ringCatSheaf) := by
    intro K _ _ hs hs'
    let k : Spec (.of K) ⟶ T := specMap Γ(T, U) K ≫ U.2.fromSpec
    let π := πU c t U (specMap Γ(T, U) K)
    have h1 : ∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0 :=
      (exists_ne_zero_iff π _).mpr (exists_ne_zero_of_iso (eU c t N U (specMap Γ(T, U) K)) hs)
    have h2 : ∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s ≠ 0 :=
      (exists_ne_zero_iff π _).mpr (exists_ne_zero_of_iso (eU c t InvariantUnderN U (specMap Γ(T, U) K)) hs')
    obtain ⟨e⟩ := exists_place_above₆ K k h1 h2
    exact ⟨eU c t N U (specMap Γ(T, U) K) ≪≫ (Scheme.Modules.pullback π.hom).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _⟩
  obtain ⟨I, hI⟩ :=
    Scheme.Modules.IsInvertible.exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper c' hH0' N' Ninv'
      (hN.pullback _) (hInvariantUnderN.pullback _) hfib' hinv'
  refine ⟨I, fun T' ψ' => ?_⟩
  rw [F_chart_iff, ← exists_fac_iff I ψ']
  exact (hI ψ').symm

end KI

section Sheaf

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N : (Limits.pullback c t).Modules)

theorem kills_quotient {A : Type u} [CommRing A] (I : Ideal A) :
    ∀ a ∈ I, (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop ((Scheme.ΓSpecIso (.of A)).inv a) = 0 := by
  intro a ha
  rw [appTop_ΓSpecIso_inv, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

theorem isomorphismLocusIdeal_unique (U : T.affineOpens) (I I' : Ideal Γ(T, U)) (h : KI c t N U I) (h' : KI c t N U I') : I = I' := by
  have key : ∀ (J J' : Ideal Γ(T, U)), KI c t N U J → KI c t N U J' → J' ≤ J := by
    intro J J' hJ hJ' a ha
    have hF : F (Limits.pullback.snd c t) N (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ U.2.fromSpec) :=
      (hJ _).mpr (kills_quotient J)
    have h1 := (hJ' _).mp hF a ha
    rw [appTop_ΓSpecIso_inv] at h1
    have h2 : Ideal.Quotient.mk J a = 0 :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (Γ(T, U) ⧸ J))).inv).1 (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  exact le_antisymm (key I' I h' h) (key I I' h h')

theorem isomorphismLocusIdeal_basicOpen (U : T.affineOpens) (f : Γ(T, U)) (I : Ideal Γ(T, U)) (h : KI c t N U I) :
    KI c t N (T.affineBasicOpen f) (I.map (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom) := by
  intro T' ψ''
  have hVU : (T.affineBasicOpen f).2.fromSpec =
      Spec.map (T.presheaf.map (homOfLE (T.basicOpen_le f)).op) ≫ U.2.fromSpec :=
    (IsAffineOpen.map_fromSpec U.2 (T.affineBasicOpen f).2 (homOfLE (T.basicOpen_le f)).op).symm
  have h1 := h (ψ'' ≫ Spec.map (T.presheaf.map (homOfLE (T.basicOpen_le f)).op))
  have hassoc : (ψ'' ≫ Spec.map (T.presheaf.map (homOfLE (T.basicOpen_le f)).op)) ≫ U.2.fromSpec =
      ψ'' ≫ (T.affineBasicOpen f).2.fromSpec := by
    rw [Category.assoc]; exact congrArg (ψ'' ≫ ·) hVU.symm
  rw [hassoc] at h1
  rw [h1]
  constructor
  · intro hk a' ha'
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
    · rintro _ ⟨a, ha, rfl⟩
      have := hk a ha
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      change ψ''.appTop ((Spec.map (CommRingCat.ofHom (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom)).appTop
        ((Scheme.ΓSpecIso (.of Γ(T, U))).inv a)) = 0 at this
      rwa [appTop_ΓSpecIso_inv] at this
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, map_mul, map_mul, hx, mul_zero]
  · intro hk a ha
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change ψ''.appTop ((Spec.map (CommRingCat.ofHom (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom)).appTop
      ((Scheme.ΓSpecIso (.of Γ(T, U))).inv a)) = 0
    rw [appTop_ΓSpecIso_inv]
    exact hk _ (Ideal.mem_map_of_mem _ ha)

def idealSheaf (hex : ∀ U : T.affineOpens, ∃ I : Ideal Γ(T, U), KI c t N U I) : T.IdealSheafData where
  ideal U := Classical.choose (hex U)
  map_ideal_basicOpen U f :=
    isomorphismLocusIdeal_unique c t N _ _ _ (isomorphismLocusIdeal_basicOpen c t N U f _ (Classical.choose_spec (hex U)))
      (Classical.choose_spec (hex (T.affineBasicOpen f)))

theorem idealSheaf_ideal_isLocusIdeal (hex : ∀ U : T.affineOpens, ∃ I : Ideal Γ(T, U), KI c t N U I) (U : T.affineOpens) :
    KI c t N U ((idealSheaf c t N hex).ideal U) :=
  Classical.choose_spec (hex U)

end Sheaf

section Main

variable {R : Type u} [CommRing R] {X T : Scheme.{u}} (c : X ⟶ Spec (.of R)) (t : T ⟶ Spec (.of R))
  (N : (Limits.pullback c t).Modules)

theorem exists_isClosedImmersion (hex : ∀ U : T.affineOpens, ∃ I : Ideal Γ(T, U), KI c t N U I) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T), (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔ F (Limits.pullback.snd c t) N ψ := by
  let 𝓘 := idealSheaf c t N hex
  refine ⟨𝓘.subscheme, 𝓘.subschemeι, inferInstance, fun {T'} ψ => ⟨?_, fun hF => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    apply F_comp

    apply F_of_openCover _ _ _ 𝓘.subschemeCover.openCover
    intro U
    change F (Limits.pullback.snd c t) N (𝓘.subschemeCover.f U ≫ 𝓘.subschemeι)
    rw [Scheme.IdealSheafData.subschemeCover_map_subschemeι, Scheme.IdealSheafData.glueDataObjι_ι]
    exact (idealSheaf_ideal_isLocusIdeal c t N hex U _).mpr (kills_quotient _)
  ·
    have hle : 𝓘 ≤ ψ.ker := by
      rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro U a ha
      rw [RingHom.mem_ker]

      let ι' : Type u := {V : T'.affineOpens // (V : T'.Opens) ≤ ψ ⁻¹ᵁ U}
      apply TopCat.Sheaf.eq_of_locally_eq' T'.sheaf (fun V : ι' => (V.1 : T'.Opens)) (ψ ⁻¹ᵁ U)
        (fun V => homOfLE V.2)
      · intro x hx
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
          T'.isBasis_affineOpens.exists_subset_of_mem_open hx (ψ ⁻¹ᵁ (U : T.Opens)).2
        exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩
      · intro V
        change T'.presheaf.map (homOfLE V.2).op (ψ.app U a) = T'.presheaf.map (homOfLE V.2).op 0
        rw [map_zero]
        change ψ.appLE U V.1 V.2 a = 0
        have hF' : F (Limits.pullback.snd c t) N (Spec.map (ψ.appLE U V.1 V.2) ≫ U.2.fromSpec) := by
          rw [IsAffineOpen.SpecMap_appLE_fromSpec ψ U.2 V.1.2 V.2]
          exact F_comp _ _ _ _ hF
        have h1 := (idealSheaf_ideal_isLocusIdeal c t N hex U _).mp hF' a ha
        change (Spec.map (CommRingCat.ofHom (ψ.appLE U V.1 V.2).hom)).appTop _ = 0 at h1
        rw [appTop_ΓSpecIso_inv] at h1
        exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1 (h1.trans (map_zero _).symm)
    refine ⟨IsClosedImmersion.lift 𝓘.subschemeι ψ (by rwa [Scheme.IdealSheafData.ker_subschemeι]), ?_⟩
    exact IsClosedImmersion.lift_fac _ _ _

theorem main [IsLocallyNoetherian T] [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    (N InvariantUnderN : (Limits.pullback c t).Modules)
    (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] (k : Spec (.of K) ⟶ T),
      (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
          SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj N)
            (SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) ψ).ringCatSheaf) :=
  exists_isClosedImmersion c t N (fun U => exists_locusIdeal c t N InvariantUnderN hH0 hN hInvariantUnderN exists_place_above₆ hinv U)

end Main

end SeesawGeneralBase

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R)) [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (N InvariantUnderN : (Limits.pullback c t).Modules)
    (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ T),
      (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
          SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj N)
            (SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) ψ).ringCatSheaf) :=
  SeesawGeneralBase.main c t hH0 N InvariantUnderN hN hInvariantUnderN exists_place_above₆ hinv
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app
attribute [-simp] PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R)) [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (N InvariantUnderN : (Limits.pullback c t).Modules)
    (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ T),
      (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
          SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj N)
            (SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) ψ).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero.AlgebraicGeometry Opposite TopologicalSpace"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.zero_app map_injective_of_isIntegral Scheme.Modules.pullback Scheme.Hom Scheme.Opens.ι_appIso Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf IsIntegral Scheme Scheme.Modules.restrictFunctor Scheme.Modules.restrictFunctorIsoPullback Scheme.Modules Scheme.Opens Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible Scheme.Modules.dual Scheme.Modules.IsFrameOn Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.Modules.IsFrameOn.bijective_self"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul Modules.Hom.zero_app ringCatSheaf Modules.pullback Hom Γ empty Opens.ι_appIso Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.restrictFunctor Modules.restrictFunctorIsoPullback restrictFunctor Modules Opens grothendieckTopology Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.IsInvertible Modules.dual Modules.IsFrameOn Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Modules.IsFrameOn.bijective_self"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul Hom.zero_app pushforward pullback presheaf Hom restrictFunctor restrictFunctorIsoPullback isSheaf restrict map_smul IsInvertible tensor dual IsFrameOn Hom.isIso_of_isIso_app_of_iSup_eq_top IsFrameOn.bijective_self"
namespace TrivialOfSectionAndDualSection
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {X : Scheme.{u}}

variable (U : X.Opens)

def restrictRingCatSheafHom : (U : Scheme.{u}).ringCatSheaf ⟶
    (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (U : Scheme.{u})) (Opens.grothendieckTopology X)).obj
        X.ringCatSheaf :=
  ⟨𝟙 _⟩

def restrictFunctor' : X.Modules ⥤ (U : Scheme.{u}).Modules :=
  SheafOfModules.pushforward (restrictRingCatSheafHom U)

lemma restrictFunctor'_eq : restrictFunctor' U = Scheme.Modules.restrictFunctor U.ι := by
  dsimp only [restrictFunctor', Scheme.Modules.restrictFunctor, restrictRingCatSheafHom]
  congr 2
  ext V : 2
  change 𝟙 _ = (forget₂ CommRingCat RingCat).map (U.ι.appIso V.unop).inv
  rw [Scheme.Opens.ι_appIso]
  rfl

def restrictFunctor'IsoPullback : restrictFunctor' U ≅ Scheme.Modules.pullback U.ι :=
  eqToIso (restrictFunctor'_eq U) ≪≫ Scheme.Modules.restrictFunctorIsoPullback U.ι

variable {U} (L : X.Modules)

lemma image_preimage_of_le {V : X.Opens} (h : V ≤ U) : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr h

section

variable (e : (restrictFunctor' U).obj L ≅ SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)

def gen₀ (W : (U : Scheme.{u}).Opens) : L.val.obj (op (U.ι ''ᵁ W)) :=
  (e.inv.val.app (op W)).hom (1 : Γ(U, W))

lemma gen₀_spec (W : (U : Scheme.{u}).Opens) (b : Γ(X, U.ι ''ᵁ W)) :
    (e.inv.val.app (op W)).hom b = b • gen₀ L e W := by
  have := (e.inv.val.app (op W)).hom.map_smul b (1 : Γ(U, W))
  rw [smul_eq_mul, mul_one] at this
  exact this

lemma gen₀_bijective (W : (U : Scheme.{u}).Opens) :
    Function.Bijective (fun b : Γ(X, U.ι ''ᵁ W) => b • gen₀ L e W) := by
  have h : Function.Bijective ((e.inv.val.app (op W)).hom) := by
    refine Function.bijective_iff_has_inverse.2 ⟨(e.hom.val.app (op W)).hom, fun b => ?_, fun m => ?_⟩
    · exact congr($(e.inv_hom_id).val.app (op W) |>.hom b)
    · exact congr($(e.hom_inv_id).val.app (op W) |>.hom m)
  exact (funext (gen₀_spec L e W) ▸ h :)

lemma gen₀_map {W W' : (U : Scheme.{u}).Opens} (i : W' ⟶ W) :
    L.val.map (U.ι.opensFunctor.map i).op (gen₀ L e W) = gen₀ L e W' := by
  have := PresheafOfModules.naturality_apply e.inv.val i.op (1 : Γ(U, W))
  rw [show ((SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf).val.map i.op) (1 : Γ(U, W)) =
    (1 : Γ(U, W')) from ((U : Scheme.{u}).presheaf.map i.op).hom.map_one] at this
  exact this.symm

omit e in

lemma bijective_smul_map_eqToHom {A B : X.Opens} (q : A = B) (t : L.val.obj (op A))
    (h : Function.Bijective (fun b : Γ(X, A) => b • t)) :
    Function.Bijective (fun a : Γ(X, B) => a • L.val.map (eqToHom q.symm : B ⟶ A).op t) := by
  subst q
  have e1 : L.val.map (eqToHom (rfl : A = A) : A ⟶ A).op t = t := by
    rw [eqToHom_refl, op_id]
    exact PresheafOfModules.InternalHom.map_id_apply (R := X.sheaf.obj) L.val _ _
  simpa only [e1] using h

def frameOf : Γ(L, U) :=
  L.val.map (eqToHom (image_preimage_of_le (U := U) le_rfl).symm : U ⟶ U.ι ''ᵁ (U.ι ⁻¹ᵁ U)).op
    (gen₀ L e (U.ι ⁻¹ᵁ U))

lemma isFrameOn_frameOf : Scheme.Modules.IsFrameOn (frameOf L e) U := by
  intro W hWU _
  have hb := bijective_smul_map_eqToHom L (image_preimage_of_le (U := U) hWU) _ (gen₀_bijective L e (U.ι ⁻¹ᵁ W))
  have key : (L.presheaf.map (homOfLE hWU).op (frameOf L e) : Γ(L, W)) =
      L.val.map (eqToHom (image_preimage_of_le (U := U) hWU).symm : W ⟶ U.ι ''ᵁ (U.ι ⁻¹ᵁ W)).op
        (gen₀ L e (U.ι ⁻¹ᵁ W)) := by
    have hle : U.ι ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ U := fun x hx => hWU hx
    change L.val.map (homOfLE hWU).op
      (L.val.map (eqToHom (image_preimage_of_le (U := U) le_rfl).symm : U ⟶ U.ι ''ᵁ (U.ι ⁻¹ᵁ U)).op
        (gen₀ L e (U.ι ⁻¹ᵁ U))) = _
    rw [← gen₀_map L e (homOfLE hle)]
    erw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
    exact PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _
  rw [key]
  exact hb

end

theorem exists_isFrameOn (hL : Scheme.Modules.IsInvertible L) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : Γ(L, U), Scheme.Modules.IsFrameOn f U := by
  obtain ⟨U, hxU, ⟨eU⟩⟩ := hL.1 x
  exact ⟨U, hxU, frameOf L ((restrictFunctor'IsoPullback U).app L ≪≫ eU), isFrameOn_frameOf L _⟩

end AlgebraicGeometry.Scheme.Modules.TrivialOfSectionAndDualSection

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.zero_app map_injective_of_isIntegral Scheme.Modules.pullback Scheme.Hom Scheme.Opens.ι_appIso Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf IsIntegral Scheme Scheme.Modules.restrictFunctor Scheme.Modules.restrictFunctorIsoPullback Scheme.Modules Scheme.Opens Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible Scheme.Modules.dual Scheme.Modules.IsFrameOn Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.Modules.IsFrameOn.bijective_self"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul Modules.Hom.zero_app ringCatSheaf Modules.pullback Hom Γ empty Opens.ι_appIso Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.restrictFunctor Modules.restrictFunctorIsoPullback restrictFunctor Modules Opens grothendieckTopology Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.IsInvertible Modules.dual Modules.IsFrameOn Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Modules.IsFrameOn.bijective_self"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul Hom.zero_app pushforward pullback presheaf Hom restrictFunctor restrictFunctorIsoPullback isSheaf restrict map_smul IsInvertible tensor dual IsFrameOn Hom.isIso_of_isIso_app_of_iSup_eq_top IsFrameOn.bijective_self"
namespace TrivialOfSectionAndDualSection
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {Y : Scheme.{u}}

abbrev fn {U : Y.Opens} (x : Γ(𝟙_ Y.Modules, U)) : Γ(Y, U) := x

lemma fn_smul {U : Y.Opens} (g : Γ(Y, U)) (x : Γ(𝟙_ Y.Modules, U)) : fn (g • x) = g * fn x := rfl

lemma fn_map {U V : Y.Opens} (i : V ⟶ U) (x : Γ(𝟙_ Y.Modules, U)) :
    fn ((𝟙_ Y.Modules).presheaf.map i.op x) = Y.presheaf.map i.op (fn x) := rfl

lemma fn_zero {U : Y.Opens} : fn (0 : Γ(𝟙_ Y.Modules, U)) = 0 := rfl

lemma app_map {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x

variable (P : Y.Modules)

def sectionOfGlobal (s : Γ(P, ⊤)) : (P : SheafOfModules Y.ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk (fun U => P.presheaf.map (homOfLE le_top).op s) (by
    intro U V i
    change (P.presheaf.map (homOfLE le_top).op ≫ P.presheaf.map i) s = _
    rw [← P.presheaf.map_comp]
    rfl)

def homOfSection (s : Γ(P, ⊤)) : 𝟙_ Y.Modules ⟶ P :=
  (SheafOfModules.unitHomEquiv P).symm (sectionOfGlobal P s)

lemma homOfSection_app (s : Γ(P, ⊤)) (U : Y.Opens) (g : Γ(𝟙_ Y.Modules, U)) :
    (homOfSection P s).app U g = fn g • P.presheaf.map (homOfLE le_top).op s := rfl

lemma map_id_top (s : Γ(P, ⊤)) : P.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op s = s := by
  change (P.presheaf.map (𝟙 _)) s = s
  rw [P.presheaf.map_id]; rfl

lemma homOfSection_ne_zero {M : Y.Modules} (s : Γ(M, ⊤)) (hs : s ≠ 0) : homOfSection M s ≠ 0 := by
  intro h
  apply hs
  have : (homOfSection M s).app ⊤ (1 : Γ(Y, ⊤)) = s := by
    rw [homOfSection_app]
    change (1 : Γ(Y, ⊤)) • _ = s
    rw [one_smul, map_id_top]
  rw [← this, h, Scheme.Modules.Hom.zero_app]; rfl

def homOfDualSection (s' : Γ(Scheme.Modules.dual P, ⊤)) : P ⟶ 𝟙_ Y.Modules :=
  (ρ_ P).inv ≫ MonoidalClosed.uncurry (homOfSection (Scheme.Modules.dual P) s')

lemma homOfDualSection_ne_zero (s' : Γ(Scheme.Modules.dual P, ⊤)) (hs' : s' ≠ 0) :
    homOfDualSection P s' ≠ 0 := by
  intro h
  have h1 : MonoidalClosed.uncurry (homOfSection (Scheme.Modules.dual P) s') = 0 := by
    have := congrArg (fun f => (ρ_ P).hom ≫ f) h
    simpa [homOfDualSection] using this
  have h2 : homOfSection (Scheme.Modules.dual P) s' = 0 := by
    rw [← MonoidalClosed.curry_uncurry (homOfSection (Scheme.Modules.dual P) s'), h1,
      MonoidalClosed.curry_eq]
    haveI : (ihom P).IsRightAdjoint := (ihom.adjunction P).isRightAdjoint
    rw [Functor.map_zero, Limits.comp_zero]
  exact homOfSection_ne_zero s' hs' h2

variable {P}

private lemma _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.bijective_self {U : Y.Opens} {f : Γ(P, U)}
    (hf : Scheme.Modules.IsFrameOn f U) : Function.Bijective fun g : Γ(Y, U) => g • f := by
  have h := hf (le_refl U) (le_refl U)
  have e : P.presheaf.map (homOfLE (le_refl U)).op f = f := by
    change (P.presheaf.map (𝟙 _)) f = f
    rw [P.presheaf.map_id]; rfl
  simpa only [e] using h

p2m_alias "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero.AlgebraicGeometry.Scheme.Modules.IsFrameOn.bijective_self" "AlgebraicGeometry.Scheme.Modules.IsFrameOn.bijective_self"

lemma subsingleton_of_eq_bot {W : Y.Opens} (h : W = ⊥) : Subsingleton Γ(Y, W) :=
  CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty h)

lemma nonempty_inf [IsIntegral Y] {U V : Y.Opens} (hU : Nonempty U) (hV : Nonempty V) :
    Nonempty (U ⊓ V : Y.Opens) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨y, hy⟩⟩ := hV
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨⟨z, hz⟩⟩

theorem map_injective_of_isInvertible [IsIntegral Y] (hP : Scheme.Modules.IsInvertible P)
    {W V : Y.Opens} (i : W ⟶ V) [hW : Nonempty W] : Function.Injective (P.presheaf.map i.op) := by
  rw [injective_iff_map_eq_zero]
  intro x hx

  choose U hyU f hf using exists_isFrameOn P hP
  have hcover : V ≤ ⨆ y : Y, V ⊓ U y := fun z hz => Opens.mem_iSup.2 ⟨z, hz, hyU z⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨P.presheaf, P.isSheaf⟩ : TopCat.Sheaf Ab Y)
    (fun y : Y => V ⊓ U y) V (fun y => homOfLE inf_le_left) hcover x 0 fun y => ?_
  change P.presheaf.map (homOfLE (inf_le_left : V ⊓ U y ≤ V)).op x =
    P.presheaf.map (homOfLE (inf_le_left : V ⊓ U y ≤ V)).op 0
  rw [map_zero]

  set V' : Y.Opens := V ⊓ U y with hV'
  have hV'U : V' ≤ U y := inf_le_right
  obtain ⟨g, hg⟩ := (hf y hV'U hV'U).2 (P.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op x)
  change g • P.presheaf.map (homOfLE hV'U).op (f y) = _ at hg
  rw [← hg]
  suffices hg0 : g = 0 by rw [hg0, zero_smul]
  rcases (V' : Set Y).eq_empty_or_nonempty with hemp | hne
  · haveI := subsingleton_of_eq_bot (Opens.coe_eq_empty.1 hemp)
    exact Subsingleton.elim _ _
  · haveI : Nonempty V' := hne.to_subtype
    haveI : Nonempty (W ⊓ V' : Y.Opens) := nonempty_inf hW inferInstance
    apply map_injective_of_isIntegral Y (homOfLE (inf_le_right : W ⊓ V' ≤ V'))
    rw [map_zero]

    have h1 : P.presheaf.map (homOfLE (inf_le_right : W ⊓ V' ≤ V')).op
        (P.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op x) = 0 := by
      have : P.presheaf.map (homOfLE (inf_le_right : W ⊓ V' ≤ V')).op
          (P.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op x) =
          P.presheaf.map (homOfLE (inf_le_left : W ⊓ V' ≤ W)).op (P.presheaf.map i.op x) := by
        change (P.presheaf.map _ ≫ P.presheaf.map _) x = (P.presheaf.map _ ≫ P.presheaf.map _) x
        rw [← P.presheaf.map_comp, ← P.presheaf.map_comp]
        rfl
      rw [this, hx, map_zero]
    rw [← hg, Scheme.Modules.map_smul] at h1
    have h2 : P.presheaf.map (homOfLE (inf_le_right : W ⊓ V' ≤ V')).op
        (P.presheaf.map (homOfLE hV'U).op (f y)) =
        P.presheaf.map (homOfLE ((inf_le_right : W ⊓ V' ≤ V').trans hV'U)).op (f y) := by
      change (P.presheaf.map _ ≫ P.presheaf.map _) (f y) = _
      rw [← P.presheaf.map_comp]
      rfl
    rw [h2] at h1
    exact ((hf y).smul_eq_zero_iff ((inf_le_right : W ⊓ V' ≤ V').trans hV'U)
      ((inf_le_right : W ⊓ V' ≤ V').trans hV'U) _).1 h1

end AlgebraicGeometry.Scheme.Modules.TrivialOfSectionAndDualSection

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.Hom.app_smul Scheme.Modules.Hom.zero_app map_injective_of_isIntegral Scheme.Modules.pullback Scheme.Hom Scheme.Opens.ι_appIso Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf IsIntegral Scheme Scheme.Modules.restrictFunctor Scheme.Modules.restrictFunctorIsoPullback Scheme.Modules Scheme.Opens Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible Scheme.Modules.dual Scheme.Modules.IsFrameOn Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Scheme.Modules.IsFrameOn.bijective_self"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul Modules.Hom.zero_app ringCatSheaf Modules.pullback Hom Γ empty Opens.ι_appIso Modules.Hom Hom.image_preimage_eq_opensRange_inf Modules.restrictFunctor Modules.restrictFunctorIsoPullback restrictFunctor Modules Opens grothendieckTopology Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.IsInvertible Modules.dual Modules.IsFrameOn Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top Modules.IsFrameOn.bijective_self"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul Hom.zero_app pushforward pullback presheaf Hom restrictFunctor restrictFunctorIsoPullback isSheaf restrict map_smul IsInvertible tensor dual IsFrameOn Hom.isIso_of_isIso_app_of_iSup_eq_top IsFrameOn.bijective_self"
namespace TrivialOfSectionAndDualSection
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

variable {Y : Scheme.{u}} {P : Y.Modules}

lemma map_map_frame {U W W' : Y.Opens} (f : Γ(P, U)) (hWU : W ≤ U) (hW'W : W' ≤ W) :
    P.presheaf.map (homOfLE hW'W).op (P.presheaf.map (homOfLE hWU).op f) =
      P.presheaf.map (homOfLE (hW'W.trans hWU)).op f := by
  change (P.presheaf.map _ ≫ P.presheaf.map _) f = _
  rw [← P.presheaf.map_comp]
  rfl

theorem hom_unit_eq_zero_of_app_frame_eq_zero [IsIntegral Y] (φ : P ⟶ 𝟙_ Y.Modules)
    {U : Y.Opens} [hU : Nonempty U] {f : Γ(P, U)} (hf : Scheme.Modules.IsFrameOn f U)
    (h0 : φ.app U f = 0) : φ = 0 := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  rw [Scheme.Modules.Hom.zero_app]
  change fn (φ.app W x) = (0 : Γ(Y, W))
  rcases (W : Set Y).eq_empty_or_nonempty with hemp | hne
  · haveI := subsingleton_of_eq_bot (Opens.coe_eq_empty.1 hemp)
    exact Subsingleton.elim _ _
  haveI : Nonempty W := hne.to_subtype
  haveI : Nonempty (W ⊓ U : Y.Opens) := nonempty_inf inferInstance hU
  apply map_injective_of_isIntegral Y (homOfLE (inf_le_left : W ⊓ U ≤ W))
  rw [map_zero, ← fn_map, ← app_map]

  obtain ⟨g, hg⟩ := (hf inf_le_right inf_le_right).2 (P.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op x)
  change g • P.presheaf.map (homOfLE inf_le_right).op f = _ at hg
  rw [← hg, Scheme.Modules.Hom.app_smul, app_map, h0, map_zero, smul_zero]

section Local

variable (s : Γ(P, ⊤)) (φ : P ⟶ 𝟙_ Y.Modules) {U : Y.Opens} {f : Γ(P, U)}

lemma exists_local_coeffs (hf : Scheme.Modules.IsFrameOn f U) :
    ∃ b b' : Γ(Y, U), P.presheaf.map (homOfLE le_top).op s = b • f ∧ fn (φ.app U f) = b' ∧
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (fn (φ.app ⊤ s)) = b * b' := by
  obtain ⟨b, hb⟩ := hf.bijective_self.2 (P.presheaf.map (homOfLE le_top).op s)
  refine ⟨b, fn (φ.app U f), hb.symm, rfl, ?_⟩
  rw [← fn_map, ← app_map, ← hb, Scheme.Modules.Hom.app_smul, fn_smul]

end Local

theorem main [IsIntegral Y] (hunit : ∀ t : Γ(Y, ⊤), t ≠ 0 → IsUnit t)
    (hP : Scheme.Modules.IsInvertible P)
    (hs : ∃ s : Γ(P, ⊤), s ≠ 0) (hs' : ∃ s' : Γ(Scheme.Modules.dual P, ⊤), s' ≠ 0) :
    Nonempty (P ≅ 𝟙_ Y.Modules) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s', hs'⟩ := hs'

  let σ : 𝟙_ Y.Modules ⟶ P := homOfSection P s
  let φ : P ⟶ 𝟙_ Y.Modules := homOfDualSection P s'
  have hφ : φ ≠ 0 := homOfDualSection_ne_zero P s' hs'

  let a : Γ(Y, ⊤) := fn (φ.app ⊤ s)

  choose U hyU f hf using exists_isFrameOn P hP
  have hcover : ⨆ y : Y, U y = ⊤ := top_le_iff.mp fun z _ => Opens.mem_iSup.2 ⟨z, hyU z⟩

  have ha : a ≠ 0 := by
    intro ha0
    let y₀ : Y := Nonempty.some inferInstance
    haveI : Nonempty (U y₀) := ⟨⟨y₀, hyU y₀⟩⟩
    obtain ⟨b, b', hb, hb', hab⟩ := exists_local_coeffs s φ (hf y₀)
    have h0 : b * b' = 0 := by rw [← hab]; change Y.presheaf.map _ a = 0; rw [ha0, map_zero]
    rcases mul_eq_zero.1 h0 with hb0 | hb'0
    ·
      apply hs
      apply map_injective_of_isInvertible hP (homOfLE (le_top : U y₀ ≤ ⊤))
      rw [map_zero, hb, hb0, zero_smul]
    ·
      apply hφ
      apply hom_unit_eq_zero_of_app_frame_eq_zero φ (hf y₀)
      change fn (φ.app (U y₀) (f y₀)) = fn 0
      rw [hb', hb'0, fn_zero]

  have hau : IsUnit a := hunit a ha
  have hσ : ∀ (y : Y) (W : Y.Opens), W ≤ U y → IsIso (σ.app W) := by
    intro y W hWU
    obtain ⟨b, b', hb, hb', hab⟩ := exists_local_coeffs s φ (hf y)
    have hbu : IsUnit b := by
      have hbb' : IsUnit (b * b') := by
        rw [← hab]
        exact hau.map (Y.presheaf.map (homOfLE (le_top : U y ≤ ⊤)).op).hom
      exact isUnit_of_mul_isUnit_left hbb'
    rw [ConcreteCategory.isIso_iff_bijective]

    have key : (σ.app W : Γ(𝟙_ Y.Modules, W) → Γ(P, W)) =
        (fun g : Γ(Y, W) => g • P.presheaf.map (homOfLE hWU).op (f y)) ∘
          (fun g : Γ(Y, W) => g * Y.presheaf.map (homOfLE hWU).op b) ∘ fn := by
      funext g
      change (homOfSection P s).app W g = _
      rw [homOfSection_app]
      simp only [Function.comp_apply]
      have hsW : P.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
          Y.presheaf.map (homOfLE hWU).op b • P.presheaf.map (homOfLE hWU).op (f y) := by
        rw [← map_map_frame s (le_top : U y ≤ ⊤) hWU, hb, Scheme.Modules.map_smul]
      rw [hsW, ← mul_smul]
    rw [key]
    have hfn : Function.Bijective (fn : Γ(𝟙_ Y.Modules, W) → Γ(Y, W)) := Function.bijective_id
    exact (hf y hWU hWU).comp
      ((IsUnit.isUnit_iff_mulRight_bijective.mp (hbu.map (Y.presheaf.map (homOfLE hWU).op).hom)).comp hfn)
  haveI : IsIso σ := Scheme.Modules.Hom.isIso_of_isIso_app_of_iSup_eq_top σ U hcover hσ
  exact ⟨(asIso σ).symm⟩

end AlgebraicGeometry.Scheme.Modules.TrivialOfSectionAndDualSection

end

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero.AlgebraicGeometry in
theorem solution
    {Y : Scheme.{u}} [IsIntegral Y] (hunit : ∀ t : Γ(Y, ⊤), t ≠ 0 → IsUnit t)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hs : ∃ s : Γ(P, ⊤), s ≠ 0) (hs' : ∃ s' : Γ(Scheme.Modules.dual P, ⊤), s' ≠ 0) :
    Nonempty (P ≅ 𝟙_ Y.Modules) :=
  AlgebraicGeometry.Scheme.Modules.TrivialOfSectionAndDualSection.main hunit hP hs hs'
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero
    {Y : Scheme.{u}} [IsIntegral Y] (hunit : ∀ t : Γ(Y, ⊤), t ≠ 0 → IsUnit t)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hs : ∃ s : Γ(P, ⊤), s ≠ 0) (hs' : ∃ s' : Γ(Scheme.Modules.dual P, ⊤), s' ≠ 0) :
    Nonempty (P ≅ 𝟙_ Y.Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace SeesawForPairs

section Algebra

variable {E : Scheme.{u}}

def dualTensorIso {B : E.Modules} (eB : B ⊗ Scheme.Modules.dual B ≅ 𝟙_ E.Modules) :
    Scheme.Modules.dual B ⊗ B ≅ 𝟙_ E.Modules :=
  β_ _ _ ≪≫ eB

def isoUnitOfIso {A B : E.Modules} (e : A ≅ B) (eB : B ⊗ Scheme.Modules.dual B ≅ 𝟙_ E.Modules) :
    A ⊗ Scheme.Modules.dual B ≅ 𝟙_ E.Modules :=
  whiskerRightIso e _ ≪≫ eB

def isoOfIsoUnit {A B : E.Modules} (h : A ⊗ Scheme.Modules.dual B ≅ 𝟙_ E.Modules)
    (eB : B ⊗ Scheme.Modules.dual B ≅ 𝟙_ E.Modules) : A ≅ B :=
  (ρ_ A).symm ≪≫ whiskerLeftIso A (dualTensorIso eB).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso h B ≪≫ λ_ B

def dualIso {A B : E.Modules} (e : A ≅ B) : Scheme.Modules.dual A ≅ Scheme.Modules.dual B :=
  ((MonoidalClosed.internalHom (C := E.Modules)).mapIso e.symm.op).app (𝟙_ E.Modules)

def dualUnitIso : Scheme.Modules.dual (𝟙_ E.Modules) ≅ 𝟙_ E.Modules :=
  (λ_ _).symm ≪≫ (Scheme.Modules.IsInvertible.dual_monoidalV2 (Scheme.Modules.isInvertible_unit E)).2.some

def pullbackTensorDualIso {E' : Scheme.{u}} (r : E' ⟶ E) (A B : E.Modules) (hB : Scheme.Modules.IsInvertible B) :
    (Scheme.Modules.pullback r).obj (A ⊗ Scheme.Modules.dual B) ≅
      (Scheme.Modules.pullback r).obj A ⊗ Scheme.Modules.dual ((Scheme.Modules.pullback r).obj B) :=
  Scheme.Modules.pullbackTensorObjIso r A _ ≪≫
    whiskerLeftIso _ (Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 r hB).some

end Algebra

section LIO

variable {E T : Scheme.{u}} (q : E ⟶ T)

theorem locallyIsoOver_congr_left {A A' B : E.Modules} (e : A ≅ A') :
    Scheme.Modules.LocallyIsoOver q A B ↔ Scheme.Modules.LocallyIsoOver q A' B :=
  ⟨fun h => (Scheme.Modules.LocallyIsoOver.of_iso q e.symm).trans h,
   fun h => (Scheme.Modules.LocallyIsoOver.of_iso q e).trans h⟩

theorem locallyIsoOver_iff_tensor_dual (A B : E.Modules) (hB : Scheme.Modules.IsInvertible B) :
    Scheme.Modules.LocallyIsoOver q A B ↔
      Scheme.Modules.LocallyIsoOver q (A ⊗ Scheme.Modules.dual B) (𝟙_ E.Modules) := by
  constructor
  · intro h τ
    obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
    let r := (q ⁻¹ᵁ U).ι
    have hBr : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback r).obj B) := hB.pullback r
    obtain ⟨eBr⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hBr).2
    exact ⟨U, hτ, ⟨pullbackTensorDualIso r A B hB ≪≫ isoUnitOfIso e eBr ≪≫
      (Scheme.Modules.pullbackTensorUnitObjIso r).symm⟩⟩
  · intro h τ
    obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
    let r := (q ⁻¹ᵁ U).ι
    have hBr : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback r).obj B) := hB.pullback r
    obtain ⟨eBr⟩ := (Scheme.Modules.IsInvertible.dual_monoidalV2 hBr).2
    exact ⟨U, hτ, ⟨isoOfIsoUnit ((pullbackTensorDualIso r A B hB).symm ≪≫ e ≪≫
      Scheme.Modules.pullbackTensorUnitObjIso r) eBr⟩⟩

end LIO

section Main

theorem main
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] [GeometricallyIntegral c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : (Limits.pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M') := by

  have hM'd := (Scheme.Modules.IsInvertible.dual_monoidalV2 hM').1
  let N : (Limits.pullback c t).Modules := M ⊗ Scheme.Modules.dual M'
  have hN : Scheme.Modules.IsInvertible N := Scheme.Modules.IsInvertible.tensor_monoidalV2 hM hM'd
  let InvariantUnderN : (Limits.pullback c t).Modules := Scheme.Modules.dual N
  have hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN := (Scheme.Modules.IsInvertible.dual_monoidalV2 hN).1

  have hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ Limits.pullback c t),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf) := by
    intro Y g ⟨e⟩
    obtain ⟨ed⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 g hN
    exact ⟨ed ≪≫ dualIso e ≪≫ dualUnitIso⟩

  have exists_place_above₆ : ∀ (K : Type u) [Field K] (k : Spec (CommRingCat.of K) ⟶ T),
      (∃ s : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N, ⊤), s ≠ 0) →
      (∃ s' : Γ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj InvariantUnderN, ⊤), s' ≠ 0) →
        Nonempty ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) k)).obj N ≅
          SheafOfModules.unit (Limits.pullback (Limits.pullback.snd c t) k).ringCatSheaf) := by
    intro K _ k hs hs'
    let Y := Limits.pullback (Limits.pullback.snd c t) k
    let g := Limits.pullback.fst (Limits.pullback.snd c t) k

    have hsq : IsPullback (g ≫ Limits.pullback.fst c t) (Limits.pullback.snd (Limits.pullback.snd c t) k) c (k ≫ t) :=
      IsPullback.paste_horiz (IsPullback.of_hasPullback (Limits.pullback.snd c t) k) (IsPullback.of_hasPullback c t)
    haveI : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral (f := c) (k ≫ t) _ _ hsq

    letI : Algebra R K := (Spec.preimage (k ≫ t)).hom.toAlgebra
    have hk : Spec.map (CommRingCat.ofHom (algebraMap R K)) = k ≫ t := by
      change Spec.map (CommRingCat.ofHom (Spec.preimage (k ≫ t)).hom) = _
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    have hsq' : IsPullback (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R K)))) c (k ≫ t) := by
      rw [← hk]; exact IsPullback.of_hasPullback _ _
    let e := IsPullback.isoIsPullback _ _ hsq hsq'
    have hsnd : Limits.pullback.snd (Limits.pullback.snd c t) k =
        e.hom ≫ Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
      (IsPullback.isoIsPullback_hom_snd _ _ hsq hsq').symm
    have hbij : Function.Bijective (Limits.pullback.snd (Limits.pullback.snd c t) k).appTop := by
      rw [hsnd, Scheme.Hom.comp_appTop]
      haveI : IsIso (e.hom.app ⊤) := inferInstance
      exact (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp (hH0 K)
    have hunit : ∀ f : Γ(Y, ⊤), f ≠ 0 → IsUnit f := by
      intro f hf
      obtain ⟨x, rfl⟩ := hbij.2 f
      obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2 x
      have hy : y ≠ 0 := by rintro rfl; exact hf (by rw [map_zero, map_zero])
      exact RingHom.isUnit_map _ (RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr hy))

    have hP : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback g).obj N) := hN.pullback g
    obtain ⟨ed⟩ := Scheme.Modules.IsInvertible.pullback_dual_monoidalV2 g hN
    have hs'' : ∃ s' : Γ(Scheme.Modules.dual ((Scheme.Modules.pullback g).obj N), ⊤), s' ≠ 0 := by
      obtain ⟨s', hs'⟩ := hs'
      refine ⟨ed.hom.app ⊤ s', fun h0 => hs' ?_⟩
      have h1 : ed.inv.app ⊤ (ed.hom.app ⊤ s') = s' := by
        change (ed.hom.app ⊤ ≫ ed.inv.app ⊤) s' = s'
        rw [← Scheme.Modules.Hom.comp_app, ed.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
      rw [← h1, h0, map_zero]
    exact Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero
      hunit _ hP hs hs''

  obtain ⟨Z, ι, hZ, huniv⟩ :=
    Scheme.Modules.IsInvertible.exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
      c hH0 t N InvariantUnderN hN hInvariantUnderN exists_place_above₆ hinv
  refine ⟨Z, ι, hZ, fun {T'} ψ => (huniv ψ).trans ?_⟩

  let g := Limits.pullback.fst (Limits.pullback.snd c t) ψ
  let q := Limits.pullback.snd (Limits.pullback.snd c t) ψ
  have e1 : (Scheme.Modules.pullback g).obj N ≅
      (Scheme.Modules.pullback g).obj M ⊗ Scheme.Modules.dual ((Scheme.Modules.pullback g).obj M') :=
    pullbackTensorDualIso g M M' hM'
  change Scheme.Modules.LocallyIsoOver q ((Scheme.Modules.pullback g).obj N) (𝟙_ _) ↔
    Scheme.Modules.LocallyIsoOver q ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj M')
  rw [locallyIsoOver_congr_left q e1, ← locallyIsoOver_iff_tensor_dual q _ _ (hM'.pullback g)]

end Main

end SeesawForPairs

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] [GeometricallyIntegral c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : (Limits.pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M') :=
  SeesawForPairs.main c hH0 t M M' hM hM'
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing
attribute [-instance] TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding OModulePresheaf

universe u

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] [GeometricallyIntegral c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : (Limits.pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper.solution
end
