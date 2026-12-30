import Mathlib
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
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.CechProjectiveComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.CohomologyOfIsomorphicComplexes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfPullbackIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.TwoAffineOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorThroughStalkQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.TensorUnitEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.StructureSheafRankOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroSchemeBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.UnitIsoLocalSectionMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.CompLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.SectionLiftingCriterion
section

namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_free_complex_quasiIso_cech_sliceAt_stalk
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace StalkSliceFreeComplex

universe u

theorem isNoetherianRing_stalk {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (y : A) : IsNoetherianRing (A.presheaf.stalk y) := by
  haveI := hA.proper
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  infer_instance

theorem isProper_pullback_snd {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    IsProper (pullback.snd f t) := by
  haveI := hA.proper; infer_instance

theorem flat_pullback_snd {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    Flat (pullback.snd f t) := by
  haveI := hA.smooth; infer_instance

theorem isInvertible_mumfordBundle {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.IsInvertible (mumfordBundle f L M) :=
  Scheme.Modules.IsInvertible.tensor_monoidalV2 (Scheme.Modules.IsInvertible.pullback _ hM)
    (Scheme.Modules.IsInvertible.tensor_monoidalV2
      (Scheme.Modules.IsInvertible.pullback _ (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1)
      (Scheme.Modules.IsInvertible.pullback _ (Scheme.Modules.IsInvertible.dual_monoidalV2 hM).1))

theorem isInvertible_slice {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules)
    (hN : Scheme.Modules.IsInvertible N) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (sliceAt f x)).obj
      (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)) :=
  Scheme.Modules.IsInvertible.pullback _
    (Scheme.Modules.IsInvertible.tensor_monoidalV2 (isInvertible_mumfordBundle f L M hM) (Scheme.Modules.IsInvertible.pullback _ hN))

end StalkSliceFreeComplex

namespace StalkModel

open TensorProduct

universe u

variable {A : Type u} [CommRing A]

theorem nonempty_kerEquiv_of_qiso {K0 K1 C0 C1 : Type u} [AddCommGroup K0] [Module A K0] [AddCommGroup K1] [Module A K1]
    [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1]
    (δ : K0 →ₗ[A] K1) (d : C0 →ₗ[A] C1) (Θ0 : K0 →ₗ[A] C0) (Θ1 : K1 →ₗ[A] C1)
    (hcomm : Θ1 ∘ₗ δ = d ∘ₗ Θ0)
    (hinj : ∀ x, δ x = 0 → Θ0 x = 0 → x = 0)
    (hsurj : ∀ y, d y = 0 → ∃ x, δ x = 0 ∧ Θ0 x = y) :
    Nonempty (LinearMap.ker δ ≃ₗ[A] LinearMap.ker d) := by
  let T : LinearMap.ker δ →ₗ[A] LinearMap.ker d := LinearMap.restrict Θ0 (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply, hx, map_zero])
  refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    have h : Θ0 (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have := hinj (x.1 - y.1) (by rw [map_sub, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2, sub_zero]) h
    exact sub_eq_zero.1 this
  · intro y
    obtain ⟨x, hx, hxy⟩ := hsurj y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem nonempty_kerModRangeEquiv_of_qiso {K0 K1 K2 C0 C1 C2 : Type u}
    [AddCommGroup K0] [Module A K0] [AddCommGroup K1] [Module A K1] [AddCommGroup K2] [Module A K2]
    [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1] [AddCommGroup C2] [Module A C2]
    (δ0 : K0 →ₗ[A] K1) (δ1 : K1 →ₗ[A] K2) (d0 : C0 →ₗ[A] C1) (d1 : C1 →ₗ[A] C2)
    (Θ0 : K0 →ₗ[A] C0) (Θ1 : K1 →ₗ[A] C1) (Θ2 : K2 →ₗ[A] C2)
    (h01 : Θ1 ∘ₗ δ0 = d0 ∘ₗ Θ0) (h12 : Θ2 ∘ₗ δ1 = d1 ∘ₗ Θ1)
    (hinj : ∀ x, δ1 x = 0 → Θ1 x ∈ LinearMap.range d0 → x ∈ LinearMap.range δ0)
    (hsurj : ∀ y, d1 y = 0 → ∃ x, δ1 x = 0 ∧ Θ1 x - y ∈ LinearMap.range d0) :
    Nonempty ((LinearMap.ker δ1 ⧸ (LinearMap.range δ0).comap (LinearMap.ker δ1).subtype) ≃ₗ[A]
      (LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype)) := by
  let T : LinearMap.ker δ1 →ₗ[A] LinearMap.ker d1 := LinearMap.restrict Θ1 (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← h12, LinearMap.comp_apply, hx, map_zero])
  have hT : (LinearMap.range δ0).comap (LinearMap.ker δ1).subtype ≤
      ((LinearMap.range d0).comap (LinearMap.ker d1).subtype).comap T := by
    rintro x ⟨z, hz⟩
    refine ⟨Θ0 z, ?_⟩
    show d0 (Θ0 z) = Θ1 x.1
    rw [← LinearMap.comp_apply, ← h01, LinearMap.comp_apply, hz]; rfl
  let Tq := Submodule.mapQ _ _ T hT
  refine ⟨LinearEquiv.ofBijective Tq ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero]
      have hq' : Submodule.Quotient.mk (T x) = (0 : LinearMap.ker d1 ⧸ _) := hq
      rw [Submodule.Quotient.mk_eq_zero] at hq'
      obtain ⟨z, hz⟩ := hq'
      have := hinj x.1 x.2 ⟨z, by rw [hz]; rfl⟩
      obtain ⟨w, hw⟩ := this
      exact ⟨w, hw⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      obtain ⟨x, hx, hxy⟩ := hsurj y.1 y.2
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      show Submodule.Quotient.mk (T ⟨x, hx⟩) = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      obtain ⟨z, hz⟩ := hxy
      exact ⟨z, by rw [hz]; rfl⟩

theorem lid_baseChange {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : R ⊗[R] M) : TensorProduct.lid R N (f.baseChange R x) = f (TensorProduct.lid R M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [LinearMap.baseChange_tmul]; simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem nonempty_equivs_of_qiso_via {R : Type u} [CommRing R] {K T C : ℕ → Type u}
    {_iK : ∀ i, AddCommGroup (K i)} {_mK : ∀ i, Module R (K i)} {_iT : ∀ i, AddCommGroup (T i)} {_mT : ∀ i, Module R (T i)}
    {_iC : ∀ i, AddCommGroup (C i)} {_mC : ∀ i, Module R (C i)}
    (δ : ∀ i, K i →ₗ[R] K (i + 1)) (δT : ∀ i, T i →ₗ[R] T (i + 1)) (d : ∀ i, C i →ₗ[R] C (i + 1))
    (Θ : ∀ i, T i →ₗ[R] C i)
    (ha : ∀ i, Θ (i + 1) ∘ₗ δT i = d i ∘ₗ Θ i)
    (hc1 : ∀ x : T 0, δT 0 x = 0 → Θ 0 x = 0 → x = 0)
    (hc2 : ∀ y, d 0 y = 0 → ∃ x : T 0, δT 0 x = 0 ∧ Θ 0 x = y)
    (hc3 : ∀ (i : ℕ) (x : T (i + 1)), δT (i + 1) x = 0 → Θ (i + 1) x ∈ LinearMap.range (d i) → x ∈ LinearMap.range (δT i))
    (hc4 : ∀ (i : ℕ) (y : C (i + 1)), d (i + 1) y = 0 →
      ∃ x : T (i + 1), δT (i + 1) x = 0 ∧ Θ (i + 1) x - y ∈ LinearMap.range (d i))
    (ι : ∀ i, K i →ₗ[R] T i) (lam : ∀ i, T i →ₗ[R] K i)
    (hli : ∀ i x, lam i (ι i x) = x) (hil : ∀ i t, ι i (lam i t) = t)
    (hιδ : ∀ i x, δT i (ι i x) = ι (i + 1) (δ i x)) (hlamδ : ∀ i t, lam (i + 1) (δT i t) = δ i (lam i t)) :
    Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] LinearMap.ker (d 0)) ∧
    ∀ i, Nonempty
      ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
       (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i + 1))).subtype)) := by
  let Ψ : ∀ i, K i →ₗ[R] C i := fun i => (Θ i).comp (ι i)
  have hΨ : ∀ i x, Ψ i x = Θ i (ι i x) := fun i x => rfl
  have hchain : ∀ i, Ψ (i + 1) ∘ₗ δ i = d i ∘ₗ Ψ i := fun i => by
    refine LinearMap.ext fun x => ?_
    show Θ (i + 1) (ι (i + 1) (δ i x)) = d i (Θ i (ι i x))
    rw [← hιδ, ← LinearMap.comp_apply, ha i, LinearMap.comp_apply]
  have hinj0 : ∀ x, δ 0 x = 0 → Ψ 0 x = 0 → x = 0 := fun x hx hΨx => by
    have := hc1 (ι 0 x) (by rw [hιδ, hx, map_zero]) hΨx
    rw [← hli 0 x, this, map_zero]
  have hsurj0 : ∀ y', d 0 y' = 0 → ∃ x, δ 0 x = 0 ∧ Ψ 0 x = y' := fun y' hy' => by
    obtain ⟨x', hx'1, hx'2⟩ := hc2 y' hy'
    exact ⟨lam 0 x', by rw [← hlamδ, hx'1, map_zero], by rw [hΨ, hil]; exact hx'2⟩
  have hinjS : ∀ (i : ℕ) (x : K (i + 1)), δ (i + 1) x = 0 → Ψ (i + 1) x ∈ LinearMap.range (d i) →
      x ∈ LinearMap.range (δ i) := fun i x hx hmem => by
    obtain ⟨w, hw⟩ := hc3 i (ι (i + 1) x) (by rw [hιδ, hx, map_zero]) hmem
    exact ⟨lam i w, by rw [← hlamδ, hw, hli]⟩
  have hsurjS : ∀ (i : ℕ) (y' : C (i + 1)), d (i + 1) y' = 0 →
      ∃ x, δ (i + 1) x = 0 ∧ Ψ (i + 1) x - y' ∈ LinearMap.range (d i) := fun i y' hy' => by
    obtain ⟨x', hx'1, hx'2⟩ := hc4 i y' hy'
    exact ⟨lam (i + 1) x', by rw [← hlamδ, hx'1, map_zero], by rw [hΨ, hil]; exact hx'2⟩
  exact ⟨nonempty_kerEquiv_of_qiso (δ 0) (d 0) (Ψ 0) (Ψ 1) (hchain 0) hinj0 hsurj0, fun i =>
    nonempty_kerModRangeEquiv_of_qiso (δ i) (δ (i + 1)) (d i) (d (i + 1)) (Ψ i) (Ψ (i + 1)) (Ψ (i + 2))
      (hchain i) (hchain (i + 1)) (hinjS i) (hsurjS i)⟩

end StalkModel

namespace StalkModel

universe u

theorem nonempty_cechEquiv_ofModules_congr {R : Type u} [CommRing R] {P : Scheme.{u}} (p p' : P ⟶ Spec (CommRingCat.of R))
    (h : p = p') (N : P.Modules) (𝔚 : P.OrderedAffineCover) :
    Nonempty ((OModulePresheaf.ofModules p N).H0 𝔚 ≃ₗ[R] (OModulePresheaf.ofModules p' N).H0 𝔚) ∧
      ∀ j : ℕ, Nonempty ((OModulePresheaf.ofModules p N).HSucc 𝔚 j ≃ₗ[R] (OModulePresheaf.ofModules p' N).HSucc 𝔚 j) := by
  subst h; exact ⟨⟨LinearEquiv.refl _ _⟩, fun j => ⟨LinearEquiv.refl _ _⟩⟩

theorem specMap_self (R : Type u) [CommRing R] : Scheme.TwoAffineOpenCover.specMap R R = 𝟙 _ := by
  show Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]; exact Spec.map_id _

end StalkModel

open TensorProduct StalkModel in

theorem StalkModel.isos_of_forall_baseChange
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
        ∀ (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
        [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
        (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
        (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
        (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
        (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
        (∀ (B : Type) [CommRing B] [Algebra R B],
          (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
            = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
              ∘ₗ Θ B i) ∧
          (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
            Θ B i (a ⊗ₜ[R] k) s
              = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                  (𝒦R.baseChange_inter_le π B s)
                  ((((Scheme.Modules.pullbackPushforwardAdjunction
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                    (𝒦R.inter s)).hom (φ i k s))) ∧
          (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
          (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
            ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
          (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
            Θ B (i + 1) x ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
            x ∈ LinearMap.range ((δ i).baseChange B)) ∧
          (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
            ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
              Θ B (i + 1) x - y ∈ LinearMap.range
                ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i))) →
        (Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
        ∀ i : ℕ, Nonempty
          ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
            G.HSucc 𝒦R i)) := by
  intro Kc iA iM iF iFr δ hδδ hvan φ hφ Θ hΘ

  let R : Type := ↥(A.presheaf.stalk y)
  let bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
  let tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
  let xR : SchemeHomOver tR f := ⟨bR, rfl⟩
  let π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
  let FR : (pullback f tR).Modules :=
    (Scheme.Modules.pullback (sliceAt f xR)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
  haveI hAff : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
  let 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
  haveI : IsProper π := StalkSliceFreeComplex.isProper_pullback_snd f hA tR
  have hFR : Scheme.Modules.IsInvertible FR := StalkSliceFreeComplex.isInvertible_slice f L M hM N hN xR

  obtain ⟨ha, -, hc1, hc2, hc3, hc4⟩ := hΘ R
  let MR := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R R))).obj FR
  let 𝔚 := 𝒦R.baseChange π R
  obtain ⟨⟨E1⟩, E1s⟩ := nonempty_equivs_of_qiso_via δ _ _ _ ha hc1 hc2 hc3 hc4
    (fun i => (TensorProduct.lid R (Kc i)).symm.toLinearMap) (fun i => (TensorProduct.lid R (Kc i)).toLinearMap)
    (fun i x => (TensorProduct.lid R (Kc i)).apply_symm_apply x) (fun i t => (TensorProduct.lid R (Kc i)).symm_apply_apply t)
    (fun i x => by
      show (δ i).baseChange R ((TensorProduct.lid R (Kc i)).symm x) = (TensorProduct.lid R (Kc (i + 1))).symm (δ i x)
      rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.baseChange_tmul])
    (fun i t => lid_baseChange (δ i) t)

  have hsM : Scheme.TwoAffineOpenCover.specMap R R = 𝟙 _ := specMap_self R
  haveI : IsIso (Scheme.TwoAffineOpenCover.specMap R R) := by rw [hsM]; infer_instance
  haveI : IsIso (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R R)) := inferInstance
  have hsnd : pullback.snd π (Scheme.TwoAffineOpenCover.specMap R R) =
      pullback.fst π (Scheme.TwoAffineOpenCover.specMap R R) ≫ π := by
    rw [pullback.condition, hsM, Category.comp_id]
  obtain ⟨⟨E2⟩, E2s⟩ := nonempty_cechEquiv_ofModules_congr _ _ hsnd MR 𝔚
  obtain ⟨⟨E3⟩, E3s⟩ := AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso_pullback_of_isIso π
    (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R R)) FR hFR MR (Iso.refl _) 𝔚 𝒦R
  refine ⟨⟨E1.trans (E2.trans E3)⟩, fun i => ?_⟩
  obtain ⟨E1i⟩ := E1s i
  obtain ⟨E2i⟩ := E2s i
  obtain ⟨E3i⟩ := E3s i
  exact ⟨E1i.trans (E2i.trans E3i)⟩

open TensorProduct StalkModel in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
    ∃ (Kc : ℕ → Type) (_ : ∀ i, AddCommGroup (Kc i)) (_ : ∀ i, Module R (Kc i))
      (_ : ∀ i, Module.Finite R (Kc i)) (_ : ∀ i, Module.Free R (Kc i))
      (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
      (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
      (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
      (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
        (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
      (Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
        ∀ i : ℕ, Nonempty
          ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
            G.HSucc 𝒦R i)) ∧
      ∀ (B : Type) [CommRing B] [Algebra R B],
        (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
          = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
            ∘ₗ Θ B i) ∧
        (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
          Θ B i (a ⊗ₜ[R] k) s
            = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                (𝒦R.baseChange_inter_le π B s)
                ((((Scheme.Modules.pullbackPushforwardAdjunction
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                  (𝒦R.inter s)).hom (φ i k s))) ∧
        (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
        (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
          ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
        (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
          Θ B (i + 1) x ∈ LinearMap.range
            ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
          x ∈ LinearMap.range ((δ i).baseChange B)) ∧
        (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
          ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
            Θ B (i + 1) x - y ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)) := by

  let R : Type := ↥(A.presheaf.stalk y)
  let bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
  let tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
  let xR : SchemeHomOver tR f := ⟨bR, rfl⟩
  let π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
  let FR : (pullback f tR).Modules :=
    (Scheme.Modules.pullback (sliceAt f xR)).obj (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
  haveI hAff : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
  let 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)

  haveI : IsNoetherianRing R := StalkSliceFreeComplex.isNoetherianRing_stalk f hA y
  haveI : IsProper π := StalkSliceFreeComplex.isProper_pullback_snd f hA tR
  haveI : Flat π := StalkSliceFreeComplex.flat_pullback_snd f hA tR
  have hFR : Scheme.Modules.IsInvertible FR := StalkSliceFreeComplex.isInvertible_slice f L M hM N hN xR

  obtain ⟨Kc, iA, iM, iF, iP, δ, hδδ, hvan, φ, hφ, Θ, hΘ⟩ :=
    AlgebraicGeometry.OModulePresheaf.exists_projective_complex_forall_baseChange_quasiIso_cech_of_locallyTrivial
      π FR hFR.1 𝒦R g (by change Fintype.card 𝒦.ι ≤ g + 1; exact h𝒦.le)

  haveI iFr : ∀ i, Module.Free R (Kc i) := fun i => Module.free_of_flat_of_isLocalRing
  have key := StalkModel.isos_of_forall_baseChange K f L hA g M hM N hN 𝒦 h𝒦 y Kc δ hδδ hvan φ hφ Θ hΘ
  exact ⟨Kc, iA, iM, iF, iFr, δ, hδδ, hvan, φ, hφ, Θ, key, hΘ⟩
end S_AlgebraicGeometry_Polarisation_exists_free_complex_quasiIso_cech_sliceAt_stalk
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open TensorProduct in

theorem AlgebraicGeometry.Polarisation.exists_free_complex_quasiIso_cech_sliceAt_stalk
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
    ∃ (Kc : ℕ → Type) (_ : ∀ i, AddCommGroup (Kc i)) (_ : ∀ i, Module R (Kc i))
      (_ : ∀ i, Module.Finite R (Kc i)) (_ : ∀ i, Module.Free R (Kc i))
      (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
      (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
      (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
      (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
        (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
      (Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
        ∀ i : ℕ, Nonempty
          ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
            G.HSucc 𝒦R i)) ∧
      ∀ (B : Type) [CommRing B] [Algebra R B],
        (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
          = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
            ∘ₗ Θ B i) ∧
        (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
          Θ B i (a ⊗ₜ[R] k) s
            = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                (𝒦R.baseChange_inter_le π B s)
                ((((Scheme.Modules.pullbackPushforwardAdjunction
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                  (𝒦R.inter s)).hom (φ i k s))) ∧
        (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
        (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
          ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
        (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
          Θ B (i + 1) x ∈ LinearMap.range
            ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
          x ∈ LinearMap.range ((δ i).baseChange B)) ∧
        (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
          ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
            Θ B (i + 1) x - y ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_free_complex_quasiIso_cech_sliceAt_stalk.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_H0_baseChange_residue_sliceAt_stalk_eq_one
attribute [-instance] AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc
attribute [-simp] NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation Opposite"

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

theorem specMap_quot {R : Type} [CommRing R] (J : Ideal R) :
    Scheme.TwoAffineOpenCover.specMap R (R ⧸ J) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  show Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) = _
  rw [Ideal.Quotient.algebraMap_eq]

end SeesawMain

namespace SeesawMain

theorem bijective_sections_quotient (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (R : Type) [CommRing R] (bR : Spec (CommRingCat.of R) ⟶ A) (I : Ideal R) :
    Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv ≫
      (pullback.snd (pullback.snd f (bR ≫ f)) (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I))).appTop).hom := by
  let π := pullback.snd f (bR ≫ f)
  let spk := Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)
  let φ : CommRingCat.of K ⟶ CommRingCat.of (R ⧸ I) := Spec.preimage (spk ≫ (bR ≫ f))
  have hφ : Spec.map (CommRingCat.ofHom φ.hom) = spk ≫ (bR ≫ f) := by
    rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage _
  have hsq : IsPullback (pullback.fst π spk ≫ pullback.fst f (bR ≫ f)) (pullback.snd π spk) f
      (Spec.map (CommRingCat.ofHom φ.hom)) := by
    rw [hφ]
    exact IsPullback.paste_horiz (IsPullback.of_hasPullback π spk) (IsPullback.of_hasPullback f (bR ≫ f))
  exact hA.bijective_specIso_inv_comp_appTop_of_isPullback φ.hom (pullback.snd π spk)
    (pullback.fst π spk ≫ pullback.fst f (bR ≫ f)) hsq

theorem finrank_H0_eq_one_of_iso_unit {R : Type} [CommRing R] (I : Ideal R) {X : Scheme.{0}}
    (πk : X ⟶ Spec (CommRingCat.of (R ⧸ I)))
    (hsep : IsSeparated πk) (F : X.Modules) (e : F ≅ 𝟙_ X.Modules)
    (hbij : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv ≫ πk.appTop).hom)
    (Kc : X.OrderedAffineCover) :
    Module.finrank (R ⧸ I) ((OModulePresheaf.ofModules πk F).H0 Kc) = 1 := by
  haveI := hsep
  obtain ⟨⟨e1⟩, -, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso πk e Kc
  rw [e1.finrank_eq]
  obtain ⟨⟨e2⟩, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_tensorUnit_unit πk Kc
  rw [e2.finrank_eq, ← OModulePresheaf.cechFinrank_zero]
  refine OModulePresheaf.cechFinrank_unit_zero_eq_one_of_bijective πk ?_ Kc
  have happ : πk.appLE ⊤ ⊤ le_top = πk.appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  show Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv ≫ πk.appLE ⊤ ⊤ le_top).hom
  rw [happ]
  exact hbij

end SeesawMain

open SeesawMain in
open TensorProduct in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (hy : y ∈ Set.range κ.base) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI kk : Type := R ⧸ IsLocalRing.maximalIdeal R
    Module.finrank kk
      ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))).obj FR)).H0 (𝒦R.baseChange π kk)) = 1 := by
  obtain ⟨y', rfl⟩ := hy
  haveI : IsClosedImmersion κ := hκ
  have ik : IsLocalRing ((A.presheaf.stalk (κ.base y')) ⧸ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) :=
    SeesawGeo.isLocalRing_quotient _ le_rfl

  have hk := trivLink K f L M hM κ hK N hN (↥(A.presheaf.stalk (κ.base y'))) (A.fromSpecStalk (κ.base y'))
    (IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) ik
  have hker : RingHom.ker (κ.stalkMap y').hom ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')) :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have hfk := (IsClosedImmersion.exists_comp_eq_specMap_comp_fromSpecStalk_iff_ker_stalkMap_le κ y' _).mpr hker
  rw [← specMap_quot] at hfk
  obtain ⟨ek⟩ := hk.mp hfk

  haveI : IsProper f := hA.proper
  have hbij := bijective_sections_quotient K f hA (↥(A.presheaf.stalk (κ.base y'))) (A.fromSpecStalk (κ.base y'))
    (IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')))
  have hsep1 : IsSeparated (pullback.snd f (A.fromSpecStalk (κ.base y') ≫ f)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have hsep2 : IsSeparated (pullback.snd (pullback.snd f (A.fromSpecStalk (κ.base y') ≫ f))
      (Scheme.TwoAffineOpenCover.specMap (↥(A.presheaf.stalk (κ.base y')))
        ((A.presheaf.stalk (κ.base y')) ⧸ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))))) :=
    MorphismProperty.pullback_snd _ _ hsep1
  exact finrank_H0_eq_one_of_iso_unit (IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) _ hsep2 _ ek hbij _
end S_AlgebraicGeometry_Polarisation_finrank_H0_baseChange_residue_sliceAt_stalk_eq_one
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict
attribute [-simp] NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open TensorProduct in

theorem AlgebraicGeometry.Polarisation.finrank_H0_baseChange_residue_sliceAt_stalk_eq_one
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (hy : y ∈ Set.range κ.base) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI kk : Type := R ⧸ IsLocalRing.maximalIdeal R
    Module.finrank kk
      ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))).obj FR)).H0 (𝒦R.baseChange π kk)) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_H0_baseChange_residue_sliceAt_stalk_eq_one.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_ker_baseChange_residue_eq_one_of_quasiIso_cech_sliceAt_stalk_of_forall
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict
attribute [-simp] NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace Dressing

theorem nonempty_ker_linearEquiv_ker_of_quasiIso_zero
    {B : Type} [CommRing B] {K0 K1 C0 C1 : Type}
    [AddCommGroup K0] [Module B K0] [AddCommGroup K1] [Module B K1]
    [AddCommGroup C0] [Module B C0] [AddCommGroup C1] [Module B C1]
    (δ : K0 →ₗ[B] K1) (d : C0 →ₗ[B] C1) (Θ0 : K0 →ₗ[B] C0) (Θ1 : K1 →ₗ[B] C1)
    (hcomm : Θ1 ∘ₗ δ = d ∘ₗ Θ0)
    (hinj : ∀ x : K0, δ x = 0 → Θ0 x = 0 → x = 0)
    (hsurj : ∀ y : C0, d y = 0 → ∃ x : K0, δ x = 0 ∧ Θ0 x = y) :
    Nonempty (LinearMap.ker δ ≃ₗ[B] LinearMap.ker d) := by

  let T : LinearMap.ker δ →ₗ[B] LinearMap.ker d :=
    LinearMap.codRestrict (LinearMap.ker d) (Θ0 ∘ₗ (LinearMap.ker δ).subtype) fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply]
      have hx : δ x.1 = 0 := x.2
      simp [hx]
  refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    have h : Θ0 (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have := hinj (x.1 - y.1) (by rw [map_sub, (LinearMap.mem_ker).1 x.2, (LinearMap.mem_ker).1 y.2, sub_self]) h
    exact sub_eq_zero.1 this
  · intro y
    obtain ⟨x, hx, hxy⟩ := hsurj y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

theorem finrank_ker_eq_of_quasiIso_zero
    {B : Type} [CommRing B] {K0 K1 C0 C1 : Type}
    [AddCommGroup K0] [Module B K0] [AddCommGroup K1] [Module B K1]
    [AddCommGroup C0] [Module B C0] [AddCommGroup C1] [Module B C1]
    (δ : K0 →ₗ[B] K1) (d : C0 →ₗ[B] C1) (Θ0 : K0 →ₗ[B] C0) (Θ1 : K1 →ₗ[B] C1)
    (hcomm : Θ1 ∘ₗ δ = d ∘ₗ Θ0)
    (hinj : ∀ x : K0, δ x = 0 → Θ0 x = 0 → x = 0)
    (hsurj : ∀ y : C0, d y = 0 → ∃ x : K0, δ x = 0 ∧ Θ0 x = y) :
    Module.finrank B (LinearMap.ker δ) = Module.finrank B (LinearMap.ker d) := by
  obtain ⟨e⟩ := nonempty_ker_linearEquiv_ker_of_quasiIso_zero δ d Θ0 Θ1 hcomm hinj hsurj
  exact e.finrank_eq

end Dressing

open TensorProduct in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (hy : y ∈ Set.range κ.base) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
        ∀ (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
        [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
        (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
        (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
        (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
        (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
        (((Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
          ∀ i : ℕ, Nonempty
            ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
              G.HSucc 𝒦R i)) ∧
        ∀ (B : Type) [CommRing B] [Algebra R B],
          (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
            = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
              ∘ₗ Θ B i) ∧
          (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
            Θ B i (a ⊗ₜ[R] k) s
              = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                  (𝒦R.baseChange_inter_le π B s)
                  ((((Scheme.Modules.pullbackPushforwardAdjunction
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                    (𝒦R.inter s)).hom (φ i k s))) ∧
          (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
          (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
            ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
          (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
            Θ B (i + 1) x ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
            x ∈ LinearMap.range ((δ i).baseChange B)) ∧
          (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
            ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
              Θ B (i + 1) x - y ∈ LinearMap.range
                ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)))) →
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (LinearMap.ker ((δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1 := by
  intro Kc _ _ _ _ δ hδδ hvan φ hφ Θ H
  obtain ⟨-, hB⟩ := H
  obtain ⟨hcomm, -, hinj, hsurj, -, -⟩ := hB (↥(A.presheaf.stalk y) ⧸ IsLocalRing.maximalIdeal ↥(A.presheaf.stalk y))
  rw [Dressing.finrank_ker_eq_of_quasiIso_zero _ _ _ _ (hcomm 0) hinj hsurj]
  exact AlgebraicGeometry.Polarisation.finrank_H0_baseChange_residue_sliceAt_stalk_eq_one K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 y hy
end S_AlgebraicGeometry_Polarisation_finrank_ker_baseChange_residue_eq_one_of_quasiIso_cech_sliceAt_stalk_of_forall
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict
attribute [-simp] NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open TensorProduct in

theorem AlgebraicGeometry.Polarisation.finrank_ker_baseChange_residue_eq_one_of_quasiIso_cech_sliceAt_stalk_of_forall
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) (hy : y ∈ Set.range κ.base) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
        ∀ (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
        [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
        (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
        (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
        (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
        (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
        (((Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
          ∀ i : ℕ, Nonempty
            ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
              G.HSucc 𝒦R i)) ∧
        ∀ (B : Type) [CommRing B] [Algebra R B],
          (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
            = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
              ∘ₗ Θ B i) ∧
          (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
            Θ B i (a ⊗ₜ[R] k) s
              = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                  (𝒦R.baseChange_inter_le π B s)
                  ((((Scheme.Modules.pullbackPushforwardAdjunction
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                    (𝒦R.inter s)).hom (φ i k s))) ∧
          (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
          (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
            ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
          (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
            Θ B (i + 1) x ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
            x ∈ LinearMap.range ((δ i).baseChange B)) ∧
          (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
            ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
              Θ B (i + 1) x - y ∈ LinearMap.range
                ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)))) →
      Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
        (LinearMap.ker ((δ 0).baseChange (R ⧸ IsLocalRing.maximalIdeal R))) = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_finrank_ker_baseChange_residue_eq_one_of_quasiIso_cech_sliceAt_stalk_of_forall.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_forall_exists_baseChange_iff_forall_exists_pullbackSection_of_quasiIso_cech_sliceAt_stalk_of_forall

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation Opposite TopologicalSpace TensorProduct"

noncomputable section

namespace UnitHomSectionsH0

section AC3
variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) (M : V.Modules)
  (K : V.OrderedAffineCover)

def chain0 (i : K.ι) : K.Idx 0 := ⟨fun _ => i, fun a b h => absurd h (by omega)⟩

theorem idx0_eq (t : K.Idx 0) : t = chain0 K (t.1 0) := by
  apply Subtype.ext
  funext j
  show t.1 j = t.1 0
  exact congrArg t.1 (Fin.eq_zero j)

theorem U_le_inter_chain0 (i : K.ι) : K.U i ≤ K.inter (chain0 K i) :=
  le_iInf fun _ => le_refl _

theorem inter_le_U (t : K.Idx 0) : K.inter t ≤ K.U (t.1 0) := K.inter_le t 0

def chain1 {i j : K.ι} (h : i < j) : K.Idx 1 :=
  ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; simpa using h)⟩

theorem inf_le_inter_chain1 {i j : K.ι} (h : i < j) : K.U i ⊓ K.U j ≤ K.inter (chain1 K h) := by
  apply le_iInf
  intro k
  fin_cases k
  · exact inf_le_left
  · exact inf_le_right

abbrev F : OModulePresheaf π := OModulePresheaf.ofModules π M

theorem res_mem_H0 (x : (F π M).obj ⊤) : (fun s : K.Idx 0 => (F π M).res (le_top : K.inter s ≤ ⊤) x) ∈ (F π M).H0 K := by
  rw [LinearMap.mem_ker]
  funext s
  rw [OModulePresheaf.d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, OModulePresheaf.res_res]
  exact add_neg_cancel _

def toH0 : (F π M).obj ⊤ →ₗ[R] (F π M).H0 K :=
  LinearMap.codRestrict ((F π M).H0 K) (LinearMap.pi fun s : K.Idx 0 => (F π M).res (le_top : K.inter s ≤ ⊤))
    (res_mem_H0 π M K)

theorem toH0_apply (x : (F π M).obj ⊤) (s : K.Idx 0) : (toH0 π M K x : (F π M).cochain K 0) s = (F π M).res le_top x := rfl

def auxiliaryTransform : TopCat.Sheaf Ab V.toTopCat := ⟨M.presheaf, Scheme.Modules.isSheaf M⟩

theorem toH0_injective : Function.Injective (toH0 π M K) := by
  intro x y hxy
  apply TopCat.Sheaf.eq_of_locally_eq' (auxiliaryTransform M) K.U ⊤ (fun i => homOfLE le_top) (K.iSup_eq_top ▸ le_refl _)
  intro i
  show (F π M).res (le_top : K.U i ≤ ⊤) x = (F π M).res le_top y
  have := congrArg (fun c : (F π M).H0 K => (F π M).res (U_le_inter_chain0 K i) ((c : (F π M).cochain K 0) (chain0 K i))) hxy
  simp only [toH0_apply, OModulePresheaf.res_res] at this
  exact this

theorem toH0_surjective : Function.Surjective (toH0 π M K) := by
  intro c
  let sf : ∀ i : K.ι, (F π M).obj (K.U i) := fun i => (F π M).res (U_le_inter_chain0 K i) ((c : (F π M).cochain K 0) (chain0 K i))
  have hsf : ∀ i, sf i = (F π M).res (U_le_inter_chain0 K i) ((c : (F π M).cochain K 0) (chain0 K i)) := fun _ => rfl
  have hker : ∀ s : K.Idx 1, (F π M).d K 0 (c : (F π M).cochain K 0) s = 0 := fun s => by
    have := c.2; rw [LinearMap.mem_ker] at this; exact congrFun this s
  have key : ∀ (W : V.Opens) (t : K.Idx 0) (i₀ : K.ι) (ht : t = chain0 K i₀) (hle : W ≤ K.inter t)
      (hle' : W ≤ K.inter (chain0 K i₀)),
      (F π M).res hle ((c : (F π M).cochain K 0) t) = (F π M).res hle' ((c : (F π M).cochain K 0) (chain0 K i₀)) := by
    intro W t i₀ ht hle hle'; subst ht; rfl
  have hcompat_lt : ∀ {i j : K.ι} (h : i < j),
      (F π M).res (inf_le_left : K.U i ⊓ K.U j ≤ K.U i) (sf i) = (F π M).res (inf_le_right : K.U i ⊓ K.U j ≤ K.U j) (sf j) := by
    intro i j h
    have h0 := hker (chain1 K h)
    rw [OModulePresheaf.d_apply, Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
    rw [add_neg_eq_zero] at h0
    have hf0 : K.face (chain1 K h) 0 = chain0 K j := by
      apply Subtype.ext; funext k; show ![i, j] (Fin.succAbove 0 k) = j
      rw [Fin.eq_zero k]; rfl
    have hf1 : K.face (chain1 K h) 1 = chain0 K i := by
      apply Subtype.ext; funext k; show ![i, j] (Fin.succAbove 1 k) = i
      rw [Fin.eq_zero k]; rfl
    have h1 := congrArg ((F π M).res (inf_le_inter_chain1 K h)) h0
    rw [OModulePresheaf.res_res, OModulePresheaf.res_res] at h1
    rw [hsf, hsf, OModulePresheaf.res_res, OModulePresheaf.res_res]
    rw [key _ _ j hf0 _ ((inf_le_right).trans (U_le_inter_chain0 K j)),
      key _ _ i hf1 _ ((inf_le_left).trans (U_le_inter_chain0 K i))] at h1
    exact h1.symm
  have hcompat : TopCat.Presheaf.IsCompatible (auxiliaryTransform M).obj K.U sf := by
    intro i j
    show (F π M).res (inf_le_left : K.U i ⊓ K.U j ≤ K.U i) (sf i) = (F π M).res (inf_le_right : K.U i ⊓ K.U j ≤ K.U j) (sf j)
    rcases lt_trichotomy i j with hij | hij | hji
    · exact hcompat_lt hij
    · subst hij; rfl
    · have := hcompat_lt hji
      have e1 : ∀ (k : K.ι) (hk : K.U i ⊓ K.U j ≤ K.U k) (hk' : K.U j ⊓ K.U i ≤ K.U k) (z : (F π M).obj (K.U k)),
          (F π M).res hk z = (F π M).res (le_of_eq (inf_comm (K.U i) (K.U j))) ((F π M).res hk' z) := by
        intro k hk hk' z; rw [OModulePresheaf.res_res]
      rw [e1 i inf_le_left inf_le_right, e1 j inf_le_right inf_le_left, this]
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' (auxiliaryTransform M) K.U ⊤ (fun i => homOfLE le_top)
    (K.iSup_eq_top ▸ le_refl _) sf hcompat
  refine ⟨s, ?_⟩
  apply Subtype.ext
  funext t
  rw [toH0_apply, idx0_eq K t]
  have hst : (F π M).res (le_top : K.U (t.1 0) ≤ ⊤) s = sf (t.1 0) := hs (t.1 0)
  have e2 : (F π M).res (le_top : K.inter (chain0 K (t.1 0)) ≤ ⊤) s =
      (F π M).res (inter_le_U K (chain0 K (t.1 0))) ((F π M).res (le_top : K.U (t.1 0) ≤ ⊤) s) :=
    ((F π M).res_res (inter_le_U K (chain0 K (t.1 0))) le_top s).symm
  rw [e2, hst, hsf]
  exact ((F π M).res_res (inter_le_U K (chain0 K (t.1 0))) (U_le_inter_chain0 K (t.1 0)) _).trans
    ((F π M).res_refl_apply _ _)

end AC3

section Sec

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (CommRingCat.of R)) (M : V.Modules)
  (K : V.OrderedAffineCover)

theorem app_map {M' N : V.Modules} (s : M' ⟶ N) {U W : V.Opens} (i : W ⟶ U) (x : Γ(M', U)) :
    N.presheaf.map i.op (s.app U x) = s.app W (M'.presheaf.map i.op x) := by
  have h := s.mapPresheaf.naturality i.op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M', U) → Γ(N, W))) h) x).symm

theorem app_eq_smul_res (s : 𝟙_ V.Modules ⟶ M) (U : V.Opens) (r : Γ(𝟙_ V.Modules, U)) :
    s.app U r = (Scheme.Modules.ofUnitSection U r) •
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) := by
  rw [app_map, ← Scheme.Modules.Hom.app_smul]
  congr 1
  show r = Scheme.Modules.ofUnitSection U r * (V.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) 1
  rw [map_one, mul_one]; rfl

theorem hom_unit_ext {s s' : 𝟙_ V.Modules ⟶ M}
    (h : s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = s'.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) : s = s' := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  rw [app_eq_smul_res M s U r, app_eq_smul_res M s' U r, h]

def sectionZeroCochain (s : 𝟙_ V.Modules ⟶ M) : (F π M).cochain K 0 :=
  fun t => s.app (K.inter t) (Scheme.Modules.toUnitSection _ 1)

theorem sectionZeroCochain_apply (s : 𝟙_ V.Modules ⟶ M) (t : K.Idx 0) :
    sectionZeroCochain π M K s t = s.app (K.inter t) (Scheme.Modules.toUnitSection _ 1) := rfl

theorem sectionZeroCochain_eq_toH0 (s : 𝟙_ V.Modules ⟶ M) :
    sectionZeroCochain π M K s = (toH0 π M K (s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) : (F π M).cochain K 0) := by
  funext t
  rw [sectionZeroCochain_apply, toH0_apply, app_eq_smul_res, Scheme.Modules.ofUnitSection_toUnitSection, one_smul]
  rfl

theorem sectionZeroCochain_mem_H0 (s : 𝟙_ V.Modules ⟶ M) : sectionZeroCochain π M K s ∈ (F π M).H0 K := by
  rw [sectionZeroCochain_eq_toH0]; exact (toH0 π M K _).2

theorem sectionZeroCochain_injective : Function.Injective (sectionZeroCochain π M K) := by
  intro s s' h
  apply hom_unit_ext
  apply toH0_injective π M K
  apply Subtype.ext
  rw [← sectionZeroCochain_eq_toH0, ← sectionZeroCochain_eq_toH0, h]

theorem exists_sectionZeroCochain_eq (c : (F π M).H0 K) : ∃ s : 𝟙_ V.Modules ⟶ M, sectionZeroCochain π M K s = (c : (F π M).cochain K 0) := by
  obtain ⟨m, hm⟩ := toH0_surjective π M K c

  let σ : M.val.sections := PresheafOfModules.sectionsMk
    (fun U => (M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m : Γ(M, U.unop)))
    (by
      intro U W i
      show M.presheaf.map i (M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m) = M.presheaf.map _ m
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl)
  refine ⟨(SheafOfModules.unitHomEquiv M).symm σ, ?_⟩
  rw [← hm]
  funext t
  rw [sectionZeroCochain_apply, toH0_apply]
  have h := SheafOfModules.unitHomEquiv_apply_coe M ((SheafOfModules.unitHomEquiv M).symm σ) (op (K.inter t))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end Sec

end UnitHomSectionsH0

namespace WB

open UnitHomSectionsH0

theorem S1_rTensor_baseChange {R : Type u} [CommRing R] {B k : Type u} [CommRing B] [CommRing k] [Algebra R B] [Algebra R k]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (δ : M →ₗ[R] N) (uₗ : B →ₗ[R] k) (w : B ⊗[R] M) :
    (δ.baseChange k) (uₗ.rTensor M w) = uₗ.rTensor N ((δ.baseChange B) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => simp [LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

theorem S2_bijective_ker {A : Type u} [CommRing A] {X0 X1 C0 C1 : Type u}
    [AddCommGroup X0] [Module A X0] [AddCommGroup X1] [Module A X1] [AddCommGroup C0] [Module A C0] [AddCommGroup C1] [Module A C1]
    (δ : X0 →ₗ[A] X1) (d : C0 →ₗ[A] C1) (Θ0 : X0 →ₗ[A] C0) (Θ1 : X1 →ₗ[A] C1)
    (ha : Θ1 ∘ₗ δ = d ∘ₗ Θ0)
    (hinj : ∀ x : X0, δ x = 0 → Θ0 x = 0 → x = 0)
    (hsurj : ∀ y : C0, d y = 0 → ∃ x : X0, δ x = 0 ∧ Θ0 x = y) :
    ∃ θ : LinearMap.ker δ → LinearMap.ker d, Function.Bijective θ ∧ ∀ x : LinearMap.ker δ, (θ x : C0) = Θ0 x := by
  have hmem : ∀ x : LinearMap.ker δ, Θ0 (x : X0) ∈ LinearMap.ker d := by
    intro x
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ha, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero]
  refine ⟨fun x => ⟨Θ0 (x : X0), hmem x⟩, ⟨?_, ?_⟩, fun x => rfl⟩
  · intro x y hxy
    have h1 : Θ0 ((x : X0) - (y : X0)) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have h2 : δ ((x : X0) - (y : X0)) = 0 := by
      rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_zero]
    exact Subtype.ext (sub_eq_zero.mp (hinj _ h2 h1))
  · intro y
    obtain ⟨x, hx, hxy⟩ := hsurj (y : C0) (LinearMap.mem_ker.mp y.2)
    exact ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, Subtype.ext hxy⟩

theorem S3_factor_eq {R : Type u} [CommRing R] {J J' : Ideal R} (h : J' ≤ J) (b : R ⧸ J') :
    Submodule.factor h b = Ideal.Quotient.factor h b := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rfl

theorem S4_surj_iff {KB Kk SB Sk : Type u} (L : KB → Kk) (Rm : SB → Sk) (TB : SB → KB) (Tk : Sk → Kk)
    (hTB : Function.Bijective TB) (hTk : Function.Bijective Tk) (hsq : ∀ s, L (TB s) = Tk (Rm s)) :
    Function.Surjective L ↔ Function.Surjective Rm := by
  constructor
  · intro hL s'
    obtain ⟨kb, hkb⟩ := hL (Tk s')
    obtain ⟨sb, rfl⟩ := hTB.2 kb
    rw [hsq] at hkb
    exact ⟨sb, hTk.1 hkb⟩
  · intro hR kk
    obtain ⟨sk, rfl⟩ := hTk.2 kk
    obtain ⟨sb, rfl⟩ := hR sk
    exact ⟨TB sb, hsq sb⟩

section Rho

variable {XB Xk : Scheme.{0}} (G : Xk ⟶ XB) {FB : XB.Modules} {Fk : Xk.Modules}
  (e : (Scheme.Modules.pullback G).obj FB ≅ Fk)

def rho {UB : XB.Opens} {Uk : Xk.Opens} (hle : Uk ≤ G ⁻¹ᵁ UB) (x : Γ(FB, UB)) : Γ(Fk, Uk) :=
  Fk.presheaf.map (homOfLE hle).op (e.hom.app _ (Scheme.Modules.pullbackLocalSection G x))

theorem rho_add {UB : XB.Opens} {Uk : Xk.Opens} (hle : Uk ≤ G ⁻¹ᵁ UB) (x y : Γ(FB, UB)) :
    rho G e hle (x + y) = rho G e hle x + rho G e hle y := by
  simp only [rho, Scheme.Modules.pullbackLocalSection_add, map_add]

theorem rho_zero {UB : XB.Opens} {Uk : Xk.Opens} (hle : Uk ≤ G ⁻¹ᵁ UB) :
    rho G e hle (0 : Γ(FB, UB)) = 0 := by
  simp only [rho, Scheme.Modules.pullbackLocalSection_zero, map_zero]

theorem iso_inv_hom_app {Y : Scheme.{0}} {M N : Y.Modules} (i : M ≅ N) (U : Y.Opens) (x : Γ(M, U)) :
    i.inv.app U (i.hom.app U x) = x := by
  have h := congrArg (fun φ : M ⟶ M => (Scheme.Modules.Hom.app φ U) x) i.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app, CategoryTheory.comp_apply,
    CategoryTheory.id_apply] using h

theorem comp_app_apply {Y : Scheme.{0}} {M N P : Y.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) (U : Y.Opens) (x : Γ(M, U)) :
    (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := by
  rw [Scheme.Modules.Hom.comp_app]; rfl

theorem map_toUnitSection_one {Y : Scheme.{0}} {U W : Y.Opens} (i : W ⟶ U) :
    (𝟙_ Y.Modules).presheaf.map i.op (Scheme.Modules.toUnitSection U 1) = Scheme.Modules.toUnitSection W 1 := by
  apply Scheme.Modules.ofUnitSection_injective
  rw [Scheme.Modules.ofUnitSection_map, Scheme.Modules.ofUnitSection_toUnitSection,
    Scheme.Modules.ofUnitSection_toUnitSection, map_one]

theorem pullbackSection_app_apply {X' Y' : Scheme.{0}} (G' : X' ⟶ Y') {M : Y'.Modules} (s : 𝟙_ Y'.Modules ⟶ M)
    (U : X'.Opens) (x : Γ(𝟙_ X'.Modules, U)) :
    (Scheme.Modules.pullbackSection G' s).app U x =
      ((Scheme.Modules.pullback G').map s).app U ((Scheme.Modules.pullbackUnitIso G').inv.app U x) := by
  rw [Scheme.Modules.pullbackSection_def]
  rfl

theorem pullbackLocalSection_toUnitSection {X' Y' : Scheme.{0}} (g : X' ⟶ Y') (U : Y'.Opens) (r : Γ(Y', U)) :
    Scheme.Modules.pullbackLocalSection g (Scheme.Modules.toUnitSection U r) =
      (Scheme.Modules.pullbackUnitIso g).inv.app (g ⁻¹ᵁ U) (Scheme.Modules.toUnitSection (g ⁻¹ᵁ U) (g.app U r)) := by
  have h := Scheme.Modules.pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection_monoidalV2 g U r
  exact (iso_inv_hom_app (Scheme.Modules.pullbackUnitIso g) (g ⁻¹ᵁ U) _).symm.trans
    (congrArg (fun y => (Scheme.Modules.pullbackUnitIso g).inv.app (g ⁻¹ᵁ U) y) h)

theorem rho_app_one (s : 𝟙_ XB.Modules ⟶ FB) {UB : XB.Opens} {Uk : Xk.Opens} (hle : Uk ≤ G ⁻¹ᵁ UB) :
    rho G e hle (s.app UB (Scheme.Modules.toUnitSection UB 1)) =
      (Scheme.Modules.pullbackSection G s ≫ e.hom).app Uk (Scheme.Modules.toUnitSection Uk 1) := by
  rw [← map_toUnitSection_one (homOfLE hle),
    ← app_map (Scheme.Modules.pullbackSection G s ≫ e.hom) (homOfLE hle) (Scheme.Modules.toUnitSection _ 1),
    comp_app_apply, pullbackSection_app_apply, rho, Scheme.Modules.pullbackLocalSection_app,
    pullbackLocalSection_toUnitSection, map_one]

end Rho

end WB

namespace SliceTransitionMaps

theorem app_map' {Y : Scheme.{0}} {M' N : Y.Modules} (s : M' ⟶ N) {U W : Y.Opens} (i : W ⟶ U) (x : Γ(M', U)) :
    N.presheaf.map i.op (s.app U x) = s.app W (M'.presheaf.map i.op x) := by
  have h := s.mapPresheaf.naturality i.op
  exact (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(M', U) → Γ(N, W))) h) x).symm

theorem map_map_eq {Y : Scheme.{0}} (M : Y.Modules) {U V W : Y.Opensᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (l : U ⟶ W) (x : Γ(M, U.unop)) :
    M.presheaf.map j (M.presheaf.map i x) = M.presheaf.map l x := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, Subsingleton.elim (i ≫ j) l]

theorem map_endo_eq {Y : Scheme.{0}} (M : Y.Modules) {U : Y.Opensᵒᵖ} (i : U ⟶ U) (x : Γ(M, U.unop)) :
    M.presheaf.map i x = x := by
  rw [Subsingleton.elim i (𝟙 U), M.presheaf.map_id]; rfl

theorem comp_congr_hom_app_pullbackLocalSection {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (g' : X ⟶ Z)
    (h : f ≫ g = g') (L : Z.Modules) (U : Z.Opens) (y : Γ(L, U)) :
    (((Scheme.Modules.pullbackComp f g).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L :
        (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅ (Scheme.Modules.pullback g').obj L)).hom.app
        (f ⁻¹ᵁ (g ⁻¹ᵁ U))
        (Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g y)) =
      ((Scheme.Modules.pullback g').obj L).presheaf.map
        (eqToHom (show f ⁻¹ᵁ (g ⁻¹ᵁ U) = g' ⁻¹ᵁ U by rw [← h]; rfl)).op
        (Scheme.Modules.pullbackLocalSection g' y) := by
  subst h
  show ((Scheme.Modules.pullbackComp f g).app L ≪≫ (Scheme.Modules.pullbackCongr rfl).app L).hom.app
      (f ⁻¹ᵁ (g ⁻¹ᵁ U)) (Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g y)) = _
  rw [Iso.trans_hom, Iso.app_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply,
    Scheme.Modules.pullbackComp_hom_app_pullbackLocalSection]
  have hc : Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g) = Iso.refl _ := by
    show eqToIso _ = _; rw [eqToIso_refl]
  rw [hc]
  simp only [Iso.refl_hom, NatTrans.id_app, Scheme.Modules.Hom.id_app]
  exact (map_endo_eq ((Scheme.Modules.pullback (f ≫ g)).obj L) _ _).symm

theorem rho_res {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (g' : X ⟶ Z) (h : f ≫ g = g')
    (L : Z.Modules) (W : Z.Opens) (AY : Y.Opens) (AX : X.Opens) (hY : AY ≤ g ⁻¹ᵁ W) (hX : AX ≤ g' ⁻¹ᵁ W)
    (eX : AX = f ⁻¹ᵁ AY) (y : Γ(L, W)) :
    ((Scheme.Modules.pullback g').obj L).presheaf.map (eqToHom eX).op
      ((((Scheme.Modules.pullbackComp f g).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L :
          (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅ (Scheme.Modules.pullback g').obj L)).hom.app
        (f ⁻¹ᵁ AY)
        (Scheme.Modules.pullbackLocalSection f
          (((Scheme.Modules.pullback g).obj L).presheaf.map (homOfLE hY).op (Scheme.Modules.pullbackLocalSection g y)))) =
      ((Scheme.Modules.pullback g').obj L).presheaf.map (homOfLE hX).op (Scheme.Modules.pullbackLocalSection g' y) := by
  have hle : f ⁻¹ᵁ AY ≤ g' ⁻¹ᵁ W := by rw [← h]; exact fun _ hx => hY hx
  rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection, ← app_map', comp_congr_hom_app_pullbackLocalSection f g g' h]
  rw [map_map_eq _ _ _ (homOfLE hle).op, map_map_eq _ _ _ (homOfLE hX).op]

end SliceTransitionMaps

namespace SliceTransitionMaps

theorem rho_res_le {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (g' : X ⟶ Z) (h : f ≫ g = g')
    (L : Z.Modules) (W : Z.Opens) (AY : Y.Opens) (AX : X.Opens) (hY : AY ≤ g ⁻¹ᵁ W) (hX : AX ≤ g' ⁻¹ᵁ W)
    (hXY : AX ≤ f ⁻¹ᵁ AY) (y : Γ(L, W)) :
    ((Scheme.Modules.pullback g').obj L).presheaf.map (homOfLE hXY).op
      ((((Scheme.Modules.pullbackComp f g).app L ≪≫ (Scheme.Modules.pullbackCongr h).app L :
          (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj L) ≅ (Scheme.Modules.pullback g').obj L)).hom.app
        (f ⁻¹ᵁ AY)
        (Scheme.Modules.pullbackLocalSection f
          (((Scheme.Modules.pullback g).obj L).presheaf.map (homOfLE hY).op (Scheme.Modules.pullbackLocalSection g y)))) =
      ((Scheme.Modules.pullback g').obj L).presheaf.map (homOfLE hX).op (Scheme.Modules.pullbackLocalSection g' y) := by
  have hle : f ⁻¹ᵁ AY ≤ g' ⁻¹ᵁ W := by rw [← h]; exact fun _ hx => hY hx
  rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection, ← app_map', comp_congr_hom_app_pullbackLocalSection f g g' h]
  rw [map_map_eq _ _ _ (homOfLE hle).op, map_map_eq _ _ _ (homOfLE hX).op]

theorem transition_tmul' {X XB Xk : Scheme.{0}} {B kk : Type} [CommRing B] [CommRing kk]
    (pB : XB ⟶ X) (pk : Xk ⟶ X) (qB : XB ⟶ Spec (CommRingCat.of B)) (qk : Xk ⟶ Spec (CommRingCat.of kk))
    (G : Xk ⟶ XB) (u : B →+* kk) (hG1 : G ≫ pB = pk)
    (FR : X.Modules) (V : X.Opens) (UB : XB.Opens) (hUB : UB ≤ pB ⁻¹ᵁ V) (Uk : Xk.Opens) (hUk : Uk ≤ pk ⁻¹ᵁ V)
    (hW : Uk ≤ G ⁻¹ᵁ UB) (c : Γ(FR, V)) (a : B)
    (hS : Xk.presheaf.map (homOfLE hW).op
        (G.app UB (qB.appLE ⊤ UB le_top ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a))) =
      qk.appLE ⊤ Uk le_top ((Scheme.ΓSpecIso (CommRingCat.of kk)).inv (u a))) :
    ((Scheme.Modules.pullback pk).obj FR).presheaf.map (homOfLE hW).op
      ((((Scheme.Modules.pullbackComp G pB).app FR ≪≫ (Scheme.Modules.pullbackCongr hG1).app FR :
          (Scheme.Modules.pullback G).obj ((Scheme.Modules.pullback pB).obj FR) ≅ (Scheme.Modules.pullback pk).obj FR)).hom.app
        (G ⁻¹ᵁ UB)
        (Scheme.Modules.pullbackLocalSection G
          ((qB.appLE ⊤ UB le_top ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a)) •
            ((Scheme.Modules.pullback pB).obj FR).presheaf.map (homOfLE hUB).op (Scheme.Modules.pullbackLocalSection pB c)))) =
      (qk.appLE ⊤ Uk le_top ((Scheme.ΓSpecIso (CommRingCat.of kk)).inv (u a))) •
        ((Scheme.Modules.pullback pk).obj FR).presheaf.map (homOfLE hUk).op (Scheme.Modules.pullbackLocalSection pk c) := by
  rw [Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.Hom.app_smul, Scheme.Modules.map_smul, hS,
    rho_res_le G pB pk hG1 FR V UB Uk hUB hUk hW c]

theorem transition_tmul_datum {X XB Xk : Scheme.{0}} {B kk : Type} [CommRing B] [CommRing kk]
    (pB : XB ⟶ X) (pk : Xk ⟶ X) (qB : XB ⟶ Spec (CommRingCat.of B)) (qk : Xk ⟶ Spec (CommRingCat.of kk))
    (G : Xk ⟶ XB) (u : B →+* kk) (hG1 : G ≫ pB = pk)
    (FR : X.Modules) (V : X.Opens) (UB : XB.Opens) (hUB : UB ≤ pB ⁻¹ᵁ V) (Uk : Xk.Opens) (hUk : Uk ≤ pk ⁻¹ᵁ V)
    (hW : Uk ≤ G ⁻¹ᵁ UB) (c : Γ(FR, V)) (a : B)
    (hS : Xk.presheaf.map (homOfLE hW).op
        (G.app UB (qB.appLE ⊤ UB le_top ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a))) =
      qk.appLE ⊤ Uk le_top ((Scheme.ΓSpecIso (CommRingCat.of kk)).inv (u a)))
    (e : (Scheme.Modules.pullback G).obj ((Scheme.Modules.pullback pB).obj FR) ≅ (Scheme.Modules.pullback pk).obj FR)
    (he : e = (Scheme.Modules.pullbackComp G pB).app FR ≪≫ (Scheme.Modules.pullbackCongr hG1).app FR) :
    ((Scheme.Modules.pullback pk).obj FR).presheaf.map (homOfLE hW).op
      (e.hom.app (G ⁻¹ᵁ UB)
        (Scheme.Modules.pullbackLocalSection G
          (a • (OModulePresheaf.ofModules qB ((Scheme.Modules.pullback pB).obj FR)).res hUB
            ((((Scheme.Modules.pullbackPushforwardAdjunction pB).unit.app FR).app V).hom c)))) =
      (u a) • (OModulePresheaf.ofModules qk ((Scheme.Modules.pullback pk).obj FR)).res hUk
        ((((Scheme.Modules.pullbackPushforwardAdjunction pk).unit.app FR).app V).hom c) := by
  subst he
  rw [OModulePresheaf.ofModules_algebraMap_smul, OModulePresheaf.ofModules_algebraMap_smul,
    Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
    OModulePresheaf.ofModules_res_apply, OModulePresheaf.ofModules_res_apply]
  exact transition_tmul' pB pk qB qk G u hG1 FR V UB hUB Uk hUk hW c a hS

end SliceTransitionMaps

namespace WB

open UnitHomSectionsH0

theorem appLE_gammaSpecIso_inv_transition {XB Xk : Scheme.{0}} {B kk : Type} [CommRing B] [CommRing kk]
    (qB : XB ⟶ Spec (CommRingCat.of B)) (qk : Xk ⟶ Spec (CommRingCat.of kk)) (G : Xk ⟶ XB) (u : B →+* kk)
    (hG : G ≫ qB = qk ≫ Spec.map (CommRingCat.ofHom u))
    (U : XB.Opens) (W : Xk.Opens) (hW : W ≤ G ⁻¹ᵁ U) (a : B) :
    Xk.presheaf.map (homOfLE hW).op (G.app U (qB.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a))) =
      qk.appLE ⊤ W le_top ((Scheme.ΓSpecIso (CommRingCat.of kk)).inv (u a)) := by
  have h1 : G.app U ≫ Xk.presheaf.map (homOfLE hW).op = G.appLE U W hW := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  have h2 : qB.appLE ⊤ U le_top ≫ G.appLE U W hW = (G ≫ qB).appLE ⊤ W le_top := by
    rw [Scheme.Hom.appLE_comp_appLE]
  have h3 : (Spec.map (CommRingCat.ofHom u)).appLE ⊤ ⊤ le_top ≫ qk.appLE ⊤ W le_top =
      (qk ≫ Spec.map (CommRingCat.ofHom u)).appLE ⊤ W le_top := by
    rw [Scheme.Hom.appLE_comp_appLE]
  have h4 : (Spec.map (CommRingCat.ofHom u)).appLE ⊤ ⊤ le_top = (Spec.map (CommRingCat.ofHom u)).appTop := by
    show _ = (Spec.map (CommRingCat.ofHom u)).app ⊤
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  have hφ : ∀ (φ ψ : Xk ⟶ Spec (CommRingCat.of B)) (h : φ = ψ) (e : W ≤ φ ⁻¹ᵁ ⊤) (e' : W ≤ ψ ⁻¹ᵁ ⊤),
      φ.appLE ⊤ W e = ψ.appLE ⊤ W e' := by
    intro φ ψ h e e'; subst h; rfl
  have key : qB.appLE ⊤ U le_top ≫ (G.app U ≫ Xk.presheaf.map (homOfLE hW).op) =
      (Spec.map (CommRingCat.ofHom u)).appTop ≫ qk.appLE ⊤ W le_top := by
    rw [h1, h2, ← h4, h3]
    exact hφ _ _ hG _ _
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of kk)).inv (u a) =
      (Spec.map (CommRingCat.ofHom u)).appTop ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    rfl
  rw [h5]
  have e := congrArg (fun φ : Γ(Spec (CommRingCat.of B), ⊤) ⟶ Γ(Xk, W) => φ ((Scheme.ΓSpecIso (CommRingCat.of B)).inv a)) key
  simpa only [CommRingCat.comp_apply] using e

section Bridge

variable {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R)) (FR : X.Modules)
  (𝒦R : X.OrderedAffineCover) (J I : Ideal R) (hJI : J ≤ I)

theorem inter_le_of
    (G : pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ⟶ pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
    (hG1 : G ≫ pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) = pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
    (t : 𝒦R.Idx 0) :
    (𝒦R.baseChange π (R ⧸ I)).inter t ≤ G ⁻¹ᵁ ((𝒦R.baseChange π (R ⧸ J)).inter t) := by
  rw [Scheme.OrderedAffineCover.baseChange_inter, Scheme.OrderedAffineCover.baseChange_inter,
    ← Scheme.Hom.comp_preimage, hG1]

theorem transition_compat_quotient_factor
    (G : pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ⟶ pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
    (e : (Scheme.Modules.pullback G).obj
        ((Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR) ≅
      (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)
    (hG1 : G ≫ pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) =
      pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
    (hG2 : G ≫ pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)) =
      pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hJI)))
    (he : e = (Scheme.Modules.pullbackComp G (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).app FR ≪≫
      (Scheme.Modules.pullbackCongr hG1).app FR)
    (Kc0 Kc1 : Type) [AddCommGroup Kc0] [Module R Kc0] [AddCommGroup Kc1] [Module R Kc1]
    (δ0 : Kc0 →ₗ[R] Kc1) (φ0 : Kc0 →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R 0)
    (ΘB0 : (R ⧸ J) ⊗[R] Kc0 →ₗ[R ⧸ J] (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ J)) 0)
    (ΘB1 : (R ⧸ J) ⊗[R] Kc1 →ₗ[R ⧸ J] (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ J)) 1)
    (haB : ΘB1 ∘ₗ δ0.baseChange (R ⧸ J) = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).d (𝒦R.baseChange π (R ⧸ J)) 0 ∘ₗ ΘB0)
    (hbB : (∀ (a : R ⧸ J) (k : Kc0) (s : 𝒦R.Idx 0),
      ΘB0 (a ⊗ₜ[R] k) s
        = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).res
            (𝒦R.baseChange_inter_le π (R ⧸ J) s)
            ((((Scheme.Modules.pullbackPushforwardAdjunction
              (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).unit.app FR).app
              (𝒦R.inter s)).hom (φ0 k s))))
    (hc1B : ∀ x : (R ⧸ J) ⊗[R] Kc0, δ0.baseChange (R ⧸ J) x = 0 → ΘB0 x = 0 → x = 0)
    (hc2B : ∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ J)) 0,
      (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).d (𝒦R.baseChange π (R ⧸ J)) 0 y = 0 → ∃ x : (R ⧸ J) ⊗[R] Kc0, δ0.baseChange (R ⧸ J) x = 0 ∧ ΘB0 x = y)
    (Θk0 : (R ⧸ I) ⊗[R] Kc0 →ₗ[R ⧸ I] (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ I)) 0)
    (Θk1 : (R ⧸ I) ⊗[R] Kc1 →ₗ[R ⧸ I] (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ I)) 1)
    (hak : Θk1 ∘ₗ δ0.baseChange (R ⧸ I) = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).d (𝒦R.baseChange π (R ⧸ I)) 0 ∘ₗ Θk0)
    (hbk : (∀ (a : R ⧸ I) (k : Kc0) (s : 𝒦R.Idx 0),
      Θk0 (a ⊗ₜ[R] k) s
        = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).res
            (𝒦R.baseChange_inter_le π (R ⧸ I) s)
            ((((Scheme.Modules.pullbackPushforwardAdjunction
              (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).unit.app FR).app
              (𝒦R.inter s)).hom (φ0 k s))))
    (hc1k : ∀ x : (R ⧸ I) ⊗[R] Kc0, δ0.baseChange (R ⧸ I) x = 0 → Θk0 x = 0 → x = 0)
    (hc2k : ∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ I)) 0,
      (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).d (𝒦R.baseChange π (R ⧸ I)) 0 y = 0 → ∃ x : (R ⧸ I) ⊗[R] Kc0, δ0.baseChange (R ⧸ I) x = 0 ∧ Θk0 x = y)
    :
    ((∀ z : (R ⧸ I) ⊗[R] Kc0, δ0.baseChange (R ⧸ I) z = 0 →
        ∃ w : (R ⧸ J) ⊗[R] Kc0, δ0.baseChange (R ⧸ J) w = 0 ∧ LinearMap.rTensor Kc0 (Submodule.factor hJI) w = z) ↔
      (∀ sk : 𝟙_ (pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I))).Modules ⟶
          (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR,
        ∃ s : 𝟙_ (pullback π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J))).Modules ⟶
          (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR,
          Scheme.Modules.pullbackSection G s ≫ e.hom = sk)) := by
  have hle : ∀ t : 𝒦R.Idx 0, (𝒦R.baseChange π (R ⧸ I)).inter t ≤ G ⁻¹ᵁ ((𝒦R.baseChange π (R ⧸ J)).inter t) :=
    inter_le_of π 𝒦R J I G hG1

  have hN1 : ∀ (w : (R ⧸ J) ⊗[R] Kc0) (t : 𝒦R.Idx 0),
      rho G e (hle t) (ΘB0 w t) = Θk0 (LinearMap.rTensor Kc0 (Submodule.factor hJI) w) t := by
    intro w t
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact rho_zero G e (hle t)
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ← hx, ← hy]
      exact rho_add G e (hle t) _ _
    | tmul a k =>
      rw [hbB, LinearMap.rTensor_tmul, hbk, S3_factor_eq]
      exact SliceTransitionMaps.transition_tmul_datum (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
        (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
        (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
        (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
        G (Ideal.Quotient.factor hJI) hG1 FR (𝒦R.inter t)
        ((𝒦R.baseChange π (R ⧸ J)).inter t) (𝒦R.baseChange_inter_le π (R ⧸ J) t)
        ((𝒦R.baseChange π (R ⧸ I)).inter t) (𝒦R.baseChange_inter_le π (R ⧸ I) t)
        (hle t) (φ0 k t) a
        (appLE_gammaSpecIso_inv_transition _ _ _ (Ideal.Quotient.factor hJI) hG2 _ _ _ a) e he

  obtain ⟨θB, hθB, hθBval⟩ := S2_bijective_ker _ _ ΘB0 ΘB1 haB hc1B hc2B
  obtain ⟨θk, hθk, hθkval⟩ := S2_bijective_ker _ _ Θk0 Θk1 hak hc1k hc2k
  let EB := Equiv.ofBijective θB hθB
  let Ek := Equiv.ofBijective θk hθk

  let πB := pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J))
  let πk := pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I))
  let FB := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR
  let Fk := (Scheme.Modules.pullback (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR
  let σB : (𝟙_ _ ⟶ FB) → LinearMap.ker ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).d (𝒦R.baseChange π (R ⧸ J)) 0) :=
    fun s => ⟨sectionZeroCochain πB FB (𝒦R.baseChange π (R ⧸ J)) s, sectionZeroCochain_mem_H0 πB FB _ s⟩
  let σk : (𝟙_ _ ⟶ Fk) → LinearMap.ker ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ I)))).obj FR)).d (𝒦R.baseChange π (R ⧸ I)) 0) :=
    fun s => ⟨sectionZeroCochain πk Fk (𝒦R.baseChange π (R ⧸ I)) s, sectionZeroCochain_mem_H0 πk Fk _ s⟩
  have hσB : Function.Bijective σB := by
    refine ⟨fun s s' h => sectionZeroCochain_injective πB FB _ (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨s, hs⟩ := exists_sectionZeroCochain_eq πB FB _ c
    exact ⟨s, Subtype.ext hs⟩
  have hσk : Function.Bijective σk := by
    refine ⟨fun s s' h => sectionZeroCochain_injective πk Fk _ (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨s, hs⟩ := exists_sectionZeroCochain_eq πk Fk _ c
    exact ⟨s, Subtype.ext hs⟩

  let TB : (𝟙_ _ ⟶ FB) → LinearMap.ker (δ0.baseChange (R ⧸ J)) := fun s => EB.symm (σB s)
  let Tk : (𝟙_ _ ⟶ Fk) → LinearMap.ker (δ0.baseChange (R ⧸ I)) := fun s => Ek.symm (σk s)
  have hTB : Function.Bijective TB := EB.symm.bijective.comp hσB
  have hTk : Function.Bijective Tk := Ek.symm.bijective.comp hσk
  have hLmem : ∀ w : LinearMap.ker (δ0.baseChange (R ⧸ J)),
      LinearMap.rTensor Kc0 (Submodule.factor hJI) (w : (R ⧸ J) ⊗[R] Kc0) ∈ LinearMap.ker (δ0.baseChange (R ⧸ I)) := by
    intro w
    rw [LinearMap.mem_ker, S1_rTensor_baseChange, LinearMap.mem_ker.mp w.2, map_zero]
  let Lm : LinearMap.ker (δ0.baseChange (R ⧸ J)) → LinearMap.ker (δ0.baseChange (R ⧸ I)) :=
    fun w => ⟨_, hLmem w⟩
  let Rm : (𝟙_ _ ⟶ FB) → (𝟙_ _ ⟶ Fk) := fun s => Scheme.Modules.pullbackSection G s ≫ e.hom

  have hsq : ∀ s, Lm (TB s) = Tk (Rm s) := by
    intro s
    apply Ek.injective
    show θk (Lm (TB s)) = Ek (Ek.symm (σk (Rm s)))
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hθkval]
    funext t
    show Θk0 (LinearMap.rTensor Kc0 (Submodule.factor hJI) (TB s : (R ⧸ J) ⊗[R] Kc0)) t = sectionZeroCochain πk Fk _ (Rm s) t
    rw [← hN1, sectionZeroCochain_apply, ← rho_app_one G e s (hle t)]
    congr 1
    have h1 : (θB (TB s) : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R (R ⧸ J)))).obj FR)).cochain (𝒦R.baseChange π (R ⧸ J)) 0) = ΘB0 (TB s : (R ⧸ J) ⊗[R] Kc0) := hθBval _
    have h2 : θB (TB s) = σB s := by
      show EB (EB.symm (σB s)) = σB s
      rw [Equiv.apply_symm_apply]
    rw [← h1, h2]
    rfl
  have key := S4_surj_iff Lm Rm TB Tk hTB hTk hsq
  constructor
  · intro H sk
    have hL : Function.Surjective Lm := by
      intro z
      obtain ⟨w, hw, hwz⟩ := H z (LinearMap.mem_ker.mp z.2)
      exact ⟨⟨w, LinearMap.mem_ker.mpr hw⟩, Subtype.ext hwz⟩
    obtain ⟨s, hs⟩ := key.mp hL sk
    exact ⟨s, hs⟩
  · intro H z hz
    have hR : Function.Surjective Rm := fun sk => H sk
    obtain ⟨w, hw⟩ := key.mpr hR ⟨z, LinearMap.mem_ker.mpr hz⟩
    exact ⟨w, LinearMap.mem_ker.mp w.2, congrArg Subtype.val hw⟩

end Bridge

end WB

set_option maxHeartbeats 1600000 in
open UnitHomSectionsH0 WB in
open TensorProduct in
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
        ∀ (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
        [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
        (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
        (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
        (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
        (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
        (((Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
          ∀ i : ℕ, Nonempty
            ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
              G.HSucc 𝒦R i)) ∧
        ∀ (B : Type) [CommRing B] [Algebra R B],
          (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
            = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
              ∘ₗ Θ B i) ∧
          (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
            Θ B i (a ⊗ₜ[R] k) s
              = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                  (𝒦R.baseChange_inter_le π B s)
                  ((((Scheme.Modules.pullbackPushforwardAdjunction
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                    (𝒦R.inter s)).hom (φ i k s))) ∧
          (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
          (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
            ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
          (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
            Θ B (i + 1) x ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
            x ∈ LinearMap.range ((δ i).baseChange B)) ∧
          (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
            ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
              Θ B (i + 1) x - y ∈ LinearMap.range
                ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)))) →
      ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ J') →
        letI X := pullback f tR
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
        letI gq : Xk ⟶ XB := pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))
            (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk) ≫ Spec.map (CommRingCat.ofHom u))
            (by rw [pullback.condition, Category.assoc, ← hfac])
        letI e : (Scheme.Modules.pullback gq).obj FB ≅ Fk :=
          (Scheme.Modules.pullbackComp gq (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).app FR ≪≫
            (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app FR
        ((∀ z : kk ⊗[R] Kc 0, (δ 0).baseChange kk z = 0 →
            ∃ w : B ⊗[R] Kc 0, (δ 0).baseChange B w = 0 ∧ LinearMap.rTensor (Kc 0) (Submodule.factor hJ') w = z) ↔
          (∀ sk : 𝟙_ Xk.Modules ⟶ Fk, ∃ s : 𝟙_ XB.Modules ⟶ FB, Scheme.Modules.pullbackSection gq s ≫ e.hom = sk)) := by
  intro Kc iAC iMod iFin iFree δ hδδ hbdd φ hφ Θ hblock J' hJ' hJ'N
  have hBJ := hblock.2 (↥(A.presheaf.stalk y) ⧸ J')
  have hBk := hblock.2 (↥(A.presheaf.stalk y) ⧸ IsLocalRing.maximalIdeal ↥(A.presheaf.stalk y))
  refine WB.transition_compat_quotient_factor _ _ _ J' _ hJ' _ _ ?_ ?_ ?_
    (Kc 0) (Kc 1) (δ 0) (φ 0) (Θ _ 0) (Θ _ 1) (hBJ.1 0) (hBJ.2.1 0) hBJ.2.2.1 hBJ.2.2.2.1
    (Θ _ 0) (Θ _ 1) (hBk.1 0) (hBk.2.1 0) hBk.2.2.1 hBk.2.2.2.1
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _
  · rfl

end
end S_AlgebraicGeometry_Polarisation_forall_exists_baseChange_iff_forall_exists_pullbackSection_of_quasiIso_cech_sliceAt_stalk_of_forall
end FermatProofs
end
section
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open TensorProduct in

theorem AlgebraicGeometry.Polarisation.forall_exists_baseChange_iff_forall_exists_pullbackSection_of_quasiIso_cech_sliceAt_stalk_of_forall
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y : A) :
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI π : pullback f tR ⟶ Spec (CommRingCat.of R) := pullback.snd f tR
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules π FR
        ∀ (Kc : ℕ → Type) [∀ i, AddCommGroup (Kc i)] [∀ i, Module R (Kc i)]
        [∀ i, Module.Finite R (Kc i)] [∀ i, Module.Free R (Kc i)]
        (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0) (_ : ∀ i, g < i → Subsingleton (Kc i))
        (φ : ∀ i, Kc i →ₗ[R] (OModulePresheaf.ofModules π FR).cochain 𝒦R i)
        (_ : ∀ i, (OModulePresheaf.ofModules π FR).d 𝒦R i ∘ₗ φ i = φ (i + 1) ∘ₗ δ i)
        (Θ : ∀ (B : Type) [CommRing B] [Algebra R B] (i : ℕ), B ⊗[R] Kc i →ₗ[B]
          (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) i),
        (((Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
          ∀ i : ℕ, Nonempty
            ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
              G.HSucc 𝒦R i)) ∧
        ∀ (B : Type) [CommRing B] [Algebra R B],
          (∀ i : ℕ, Θ B (i + 1) ∘ₗ (δ i).baseChange B
            = (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i
              ∘ₗ Θ B i) ∧
          (∀ (i : ℕ) (a : B) (k : Kc i) (s : 𝒦R.Idx i),
            Θ B i (a ⊗ₜ[R] k) s
              = a • (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).res
                  (𝒦R.baseChange_inter_le π B s)
                  ((((Scheme.Modules.pullbackPushforwardAdjunction
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).unit.app FR).app
                    (𝒦R.inter s)).hom (φ i k s))) ∧
          (∀ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 → Θ B 0 x = 0 → x = 0) ∧
          (∀ y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) 0,
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) 0 y = 0 →
            ∃ x : B ⊗[R] Kc 0, (δ 0).baseChange B x = 0 ∧ Θ B 0 x = y) ∧
          (∀ (i : ℕ) (x : B ⊗[R] Kc (i + 1)), (δ (i + 1)).baseChange B x = 0 →
            Θ B (i + 1) x ∈ LinearMap.range
              ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                ((Scheme.Modules.pullback
                  (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i) →
            x ∈ LinearMap.range ((δ i).baseChange B)) ∧
          (∀ (i : ℕ) (y : (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).cochain (𝒦R.baseChange π B) (i + 1)),
            (OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
              ((Scheme.Modules.pullback
                (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) (i + 1) y = 0 →
            ∃ x : B ⊗[R] Kc (i + 1), (δ (i + 1)).baseChange B x = 0 ∧
              Θ B (i + 1) x - y ∈ LinearMap.range
                ((OModulePresheaf.ofModules (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R B))
                  ((Scheme.Modules.pullback
                    (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).obj FR)).d (𝒦R.baseChange π B) i)))) →
      ∀ (J' : Ideal R) (hJ' : J' ≤ IsLocalRing.maximalIdeal R), (∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ J') →
        letI X := pullback f tR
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
        letI gq : Xk ⟶ XB := pullback.lift (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R kk))
            (pullback.snd π (Scheme.TwoAffineOpenCover.specMap R kk) ≫ Spec.map (CommRingCat.ofHom u))
            (by rw [pullback.condition, Category.assoc, ← hfac])
        letI e : (Scheme.Modules.pullback gq).obj FB ≅ Fk :=
          (Scheme.Modules.pullbackComp gq (pullback.fst π (Scheme.TwoAffineOpenCover.specMap R B))).app FR ≪≫
            (Scheme.Modules.pullbackCongr (pullback.lift_fst _ _ _)).app FR
        ((∀ z : kk ⊗[R] Kc 0, (δ 0).baseChange kk z = 0 →
            ∃ w : B ⊗[R] Kc 0, (δ 0).baseChange B w = 0 ∧ LinearMap.rTensor (Kc 0) (Submodule.factor hJ') w = z) ↔
          (∀ sk : 𝟙_ Xk.Modules ⟶ Fk, ∃ s : 𝟙_ XB.Modules ⟶ FB, Scheme.Modules.pullbackSection gq s ≫ e.hom = sk)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_forall_exists_baseChange_iff_forall_exists_pullbackSection_of_quasiIso_cech_sliceAt_stalk_of_forall.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_free_complex_cech_sliceAt_stalk_and_seesaw
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace Dressing

theorem ker_stalkMap_le_maximalIdeal {KM A : Scheme.{0}} (κ : KM ⟶ A) (y' : KM) :
    RingHom.ker (κ.stalkMap y').hom ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')) := by
  intro a ha
  rw [RingHom.mem_ker] at ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h := hu.map (κ.stalkMap y').hom
  rw [ha] at h
  exact not_isUnit_zero h

theorem isArtinianRing_stalk_of_isFinite (K : Type) [Field K] {KM : Scheme.{0}}
    (p : KM ⟶ Spec (CommRingCat.of K)) [IsFinite p] (y' : KM) :
    IsArtinianRing (KM.presheaf.stalk y') := by
  obtain ⟨hAff, hfin⟩ := (HasAffineProperty.iff_of_isAffine (P := @IsFinite)).1 (inferInstance : IsFinite p)

  letI : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(KM, ⊤) := p.appTop.hom.toAlgebra
  haveI : Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(KM, ⊤) := hfin
  have hF : IsField Γ(Spec (CommRingCat.of K), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField K)
  letI : Field Γ(Spec (CommRingCat.of K), ⊤) := hF.toField
  haveI : IsArtinianRing Γ(KM, ⊤) := IsArtinianRing.of_finite Γ(Spec (CommRingCat.of K), ⊤) _

  have hU : IsAffineOpen (⊤ : KM.Opens) := isAffineOpen_top KM
  letI := TopCat.Presheaf.algebra_section_stalk KM.presheaf (⟨y', trivial⟩ : (⊤ : KM.Opens))
  have hloc := hU.isLocalization_stalk ⟨y', trivial⟩
  exact IsArtinianRing.localization_artinian (hU.primeIdealOf ⟨y', trivial⟩).asIdeal.primeCompl _

theorem exists_maximalIdeal_pow_le_ker_stalkMap (K : Type) [Field K] {KM A : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of K)) (κ : KM ⟶ A) (hfin : IsFinite (κ ≫ f)) (y' : KM) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y')) ^ n ≤ RingHom.ker (κ.stalkMap y').hom := by
  haveI := hfin
  haveI : IsArtinianRing (KM.presheaf.stalk y') := isArtinianRing_stalk_of_isFinite K (κ ≫ f) y'
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := KM.presheaf.stalk y')
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
  refine ⟨n, ?_⟩

  have hmap : (IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))).map (κ.stalkMap y').hom ≤
      IsLocalRing.maximalIdeal (KM.presheaf.stalk y') :=
    IsLocalRing.map_maximalIdeal_le (κ.stalkMap y').hom
  intro a ha
  rw [RingHom.mem_ker]
  have h1 : (κ.stalkMap y').hom a ∈ (IsLocalRing.maximalIdeal (KM.presheaf.stalk y')) ^ n := by
    have : (κ.stalkMap y').hom a ∈ ((IsLocalRing.maximalIdeal (A.presheaf.stalk (κ.base y'))) ^ n).map (κ.stalkMap y').hom :=
      Ideal.mem_map_of_mem _ ha
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono hmap n this
  rwa [hn] at h1

end Dressing

open TensorProduct in
set_option maxHeartbeats 1600000 in

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y' : KM) :
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    letI 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
    letI I : Ideal R := RingHom.ker (κ.stalkMap y').hom
    ∃ (Kc : ℕ → Type) (_ : ∀ i, AddCommGroup (Kc i)) (_ : ∀ i, Module R (Kc i))
      (_ : ∀ i, Module.Finite R (Kc i)) (_ : ∀ i, Module.Free R (Kc i))
      (_ : ∀ i, g < i → Subsingleton (Kc i))
      (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0),
      Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
      (∀ i : ℕ, Nonempty
        ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
          G.HSucc 𝒦R i)) ∧
      I ≤ 𝔪 ∧ (∃ n : ℕ, 𝔪 ^ n ≤ I) ∧
      Module.finrank (R ⧸ 𝔪) (LinearMap.ker ((δ 0).baseChange (R ⧸ 𝔪))) = 1 ∧
      ∀ (J' : Ideal R) (hJ' : J' ≤ 𝔪), (∃ n : ℕ, 𝔪 ^ n ≤ J') →
        ((∀ z : (R ⧸ 𝔪) ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ 𝔪) z = 0 →
            ∃ w : (R ⧸ J') ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ J') w = 0 ∧
              LinearMap.rTensor (Kc 0) (Submodule.factor hJ') w = z) ↔ I ≤ J') := by
  obtain ⟨Kc, i1, i2, i3, i4, δ, hdd, hbdd, φ, hφ, Θ, hiso, hΘ⟩ :=
    AlgebraicGeometry.Polarisation.exists_free_complex_quasiIso_cech_sliceAt_stalk K f L hA g M hM N hN 𝒦 h𝒦 (κ.base y')
  refine ⟨Kc, i1, i2, i3, i4, hbdd, δ, hdd, hiso.1, hiso.2, Dressing.ker_stalkMap_le_maximalIdeal κ y',
    Dressing.exists_maximalIdeal_pow_le_ker_stalkMap K f κ hfin y', ?_, ?_⟩
  · exact AlgebraicGeometry.Polarisation.finrank_ker_baseChange_residue_eq_one_of_quasiIso_cech_sliceAt_stalk_of_forall
      K f L hc hA g M hM κ hκ hfin hK N hN 𝒦 h𝒦 (κ.base y') ⟨y', rfl⟩ Kc δ hdd hbdd φ hφ Θ ⟨hiso, hΘ⟩
  · intro J' hJ' hJ'N
    rw [AlgebraicGeometry.Polarisation.forall_exists_baseChange_iff_forall_exists_pullbackSection_of_quasiIso_cech_sliceAt_stalk_of_forall
      K f L hA g M hM N hN 𝒦 h𝒦 (κ.base y') Kc δ hdd hbdd φ hφ Θ ⟨hiso, hΘ⟩ J' hJ' hJ'N,
      AlgebraicGeometry.Polarisation.forall_exists_pullbackSection_eq_iff_exists_comp_eq_of_mem_range
      K f L hc hA M hM κ hκ hfin hK N hN (κ.base y') ⟨y', rfl⟩ J' hJ' hJ'N]
    exact AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_specMap_comp_fromSpecStalk_iff_ker_stalkMap_le κ y' J'
end S_AlgebraicGeometry_Polarisation_exists_free_complex_cech_sliceAt_stalk_and_seesaw
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

open TensorProduct in

theorem AlgebraicGeometry.Polarisation.exists_free_complex_cech_sliceAt_stalk_and_seesaw
    (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    {KM : Scheme.{0}} (κ : KM ⟶ A) (hκ : IsClosedImmersion κ) (hfin : IsFinite (κ ≫ f))
    (hK : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      (∃ x₀ : Spec (CommRingCat.of R) ⟶ KM, x₀ ≫ κ = x.1) ↔ L.IsInStabilizer M t x)
    (N : A.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝒦 : A.OrderedAffineCover) (h𝒦 : Fintype.card 𝒦.ι = g + 1) (y' : KM) :
    letI y : A := κ.base y'
    letI R : Type := ↥(A.presheaf.stalk y)
    letI bR : Spec (CommRingCat.of R) ⟶ A := A.fromSpecStalk y
    letI tR : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K) := bR ≫ f
    letI xR : SchemeHomOver tR f := ⟨bR, rfl⟩
    letI FR : (pullback f tR).Modules :=
      (Scheme.Modules.pullback (sliceAt f xR)).obj
        (mumfordBundle f L M ⊗ (Scheme.Modules.pullback (pullback.snd f f)).obj N)
    letI _ : IsAffineHom (pullback.fst f tR) := MorphismProperty.pullback_fst _ _ inferInstance
    letI 𝒦R : (pullback f tR).OrderedAffineCover := 𝒦.comap (pullback.fst f tR)
    letI G := OModulePresheaf.ofModules (pullback.snd f tR) FR
    letI 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
    letI I : Ideal R := RingHom.ker (κ.stalkMap y').hom
    ∃ (Kc : ℕ → Type) (_ : ∀ i, AddCommGroup (Kc i)) (_ : ∀ i, Module R (Kc i))
      (_ : ∀ i, Module.Finite R (Kc i)) (_ : ∀ i, Module.Free R (Kc i))
      (_ : ∀ i, g < i → Subsingleton (Kc i))
      (δ : ∀ i, Kc i →ₗ[R] Kc (i + 1)) (_ : ∀ i, δ (i + 1) ∘ₗ δ i = 0),
      Nonempty (LinearMap.ker (δ 0) ≃ₗ[R] G.H0 𝒦R) ∧
      (∀ i : ℕ, Nonempty
        ((LinearMap.ker (δ (i + 1)) ⧸ (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) ≃ₗ[R]
          G.HSucc 𝒦R i)) ∧
      I ≤ 𝔪 ∧ (∃ n : ℕ, 𝔪 ^ n ≤ I) ∧
      Module.finrank (R ⧸ 𝔪) (LinearMap.ker ((δ 0).baseChange (R ⧸ 𝔪))) = 1 ∧
      ∀ (J' : Ideal R) (hJ' : J' ≤ 𝔪), (∃ n : ℕ, 𝔪 ^ n ≤ J') →
        ((∀ z : (R ⧸ 𝔪) ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ 𝔪) z = 0 →
            ∃ w : (R ⧸ J') ⊗[R] Kc 0, (δ 0).baseChange (R ⧸ J') w = 0 ∧
              LinearMap.rTensor (Kc 0) (Submodule.factor hJ') w = z) ↔ I ≤ J') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_free_complex_cech_sliceAt_stalk_and_seesaw.solution
end
