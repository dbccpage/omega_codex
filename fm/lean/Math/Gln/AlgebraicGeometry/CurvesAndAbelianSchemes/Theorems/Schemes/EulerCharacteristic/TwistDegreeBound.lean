import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Constructions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPowerBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.Additivity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasicoherentPresheaves.ExactSequenceTensorFlat
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.PushforwardStructureSheafCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.BijectiveHomEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.FunctionFieldPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IdealSheafTensorPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.AffineBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.AffineSectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.Proper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.TensorCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyFree.ProjectiveSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.KernelQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.KernelCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.FrameOffSupport
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Polynomials.ForwardDifferencePolynomialCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.DevissageInduction
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg
attribute [-instance] ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite"
open scoped TensorProduct

namespace SectionTwistStep

open AlgebraicGeometry.OModulePresheaf

section General

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))

include hL in
theorem locTriv_tensorPow (n : ℕ) : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj (L.tensorPow n) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  suffices h : Scheme.Modules.IsInvertible (L.tensorPow n) from h.1
  induction n with
  | zero => exact Scheme.Modules.isInvertible_unit V
  | succ n ih => exact ih.tensor ⟨hL⟩

include hL in
theorem coh_twist (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent) (n : ℕ) :
    (G.twist (L.tensorPow n)).IsCoherent ∧ (G.twist (L.tensorPow n)).IsQuasicoherent :=
  ⟨(G.isQuasicoherent_isCoherent_supportedIn_tensor (ofModules π (L.tensorPow n))).2.1 hc
      (isCoherent_ofModules_of_locallyTrivial π _ (locTriv_tensorPow L hL n)),
    (G.isQuasicoherent_isCoherent_supportedIn_tensor (ofModules π (L.tensorPow n))).1 hq
      (isQuasicoherent_ofModules_of_locallyTrivial π _ (locTriv_tensorPow L hL n))⟩

include hL in
theorem cechFinite_twist [IsProper π] (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent) (n : ℕ) :
    (G.twist (L.tensorPow n)).CechFinite K :=
  (G.twist (L.tensorPow n)).cechFinite_of_isProper (coh_twist π L hL G hc hq n).1 (coh_twist π L hL G hc hq n).2 K

include hL in
theorem flat_sections (n : ℕ) (U : V.affineOpens) : Module.Flat Γ(V, U.1) ((ofModules π (L.tensorPow n)).obj U.1) := by
  haveI := Scheme.Modules.projective_sections_of_locallyTrivial (L.tensorPow n) (locTriv_tensorPow L hL n) U
  show Module.Flat Γ(V, U.1) Γ(L.tensorPow n, U.1)
  exact Module.Flat.of_projective

include hL in

theorem eulerChar_twist_add [IsProper π] {G₁ G₂ G₃ : OModulePresheaf π} (S : AffSES G₁ G₂ G₃)
    (h₁c : G₁.IsCoherent) (h₁q : G₁.IsQuasicoherent) (h₂c : G₂.IsCoherent) (h₂q : G₂.IsQuasicoherent)
    (h₃c : G₃.IsCoherent) (h₃q : G₃.IsQuasicoherent) (n : ℕ) :
    (G₂.twist (L.tensorPow n)).eulerChar K =
      (G₁.twist (L.tensorPow n)).eulerChar K + (G₃.twist (L.tensorPow n)).eulerChar K := by
  obtain ⟨S', -⟩ := exists_affSES_tensor_of_flat S (ofModules π (L.tensorPow n)) (flat_sections π L hL n)
  exact eulerChar_eq_add_of_affSES S' K (cechFinite_twist π K L hL G₁ h₁c h₁q n)
    (cechFinite_twist π K L hL G₂ h₂c h₂q n) (cechFinite_twist π K L hL G₃ h₃c h₃q n)

theorem eulerChar_eq_of_bijective [IsSeparated π] {F G : OModulePresheaf π} (φ : AffHom F G)
    (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U)) : F.eulerChar K = G.eulerChar K := by
  obtain ⟨⟨e0⟩, hS⟩ := AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective φ hφ K
  have h : ∀ i, F.cechFinrank K i = G.cechFinrank K i := by
    intro i
    cases i with
    | zero => exact e0.finrank_eq
    | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq
  rw [eulerChar_def, eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

end General

section Setup

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)

noncomputable abbrev ZZ : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme

private noncomputable abbrev _root_.SectionTwistStep.ι : ZZ Z₀ ⟶ V := (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι

p2m_export "SectionTwistStep" "ι"

noncomputable abbrev OZ : OModulePresheaf π := pushforwardUnit π (ι Z₀)

variable (I : (ZZ Z₀).IdealSheafData)

noncomputable abbrev ιI : I.subscheme ⟶ V := I.subschemeι ≫ ι Z₀

noncomputable abbrev IdealSubschemeStructureModule : OModulePresheaf π := pushforwardUnit π (ιI Z₀ I)

noncomputable abbrev W (U : V.affineOpens) : (ZZ Z₀).affineOpens := ⟨ι Z₀ ⁻¹ᵁ U.1, U.2.preimage _⟩

theorem W_le {U U' : V.affineOpens} (h : U.1 ≤ U'.1) : (W Z₀ U).1 ≤ (W Z₀ U').1 :=
  (Opens.map (ι Z₀).base).monotone h

theorem res_rfl {X : Scheme.{u}} (O : X.Opens) (x : Γ(X, O)) : X.presheaf.map (homOfLE (le_refl O)).op x = x := by
  rw [Subsingleton.elim (homOfLE (le_refl O)).op (𝟙 (op O)), X.presheaf.map_id]; rfl

theorem appLE_rfl_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (a : Γ(Y, U)) :
    f.appLE U (f ⁻¹ᵁ U) le_rfl a = f.app U a := by
  show X.presheaf.map (homOfLE (le_refl _)).op (f.app U a) = _
  exact res_rfl _ _

theorem appLE_comp_apply (U : V.Opens) (a : Γ(V, U)) :
    (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (ι Z₀ ⁻¹ᵁ U)) from (ιI Z₀ I).appLE U ((ιI Z₀ I) ⁻¹ᵁ U) le_rfl a) =
      I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) ((ι Z₀).appLE U (ι Z₀ ⁻¹ᵁ U) le_rfl a) := by
  rw [appLE_rfl_apply, appLE_rfl_apply]
  rfl

noncomputable def rho : Hom (OZ π Z₀) (IdealSubschemeStructureModule π Z₀ I) where
  app U :=
    { toFun := fun x => show Γ(I.subscheme, (ιI Z₀ I) ⁻¹ᵁ U) from I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        letI := Scheme.TwoAffineOpenCover.algebraOfHom π U
        show I.subschemeι.app _ ((Scheme.TwoAffineOpenCover.algebraOfHom (ι Z₀ ≫ π) (ι Z₀ ⁻¹ᵁ U)).algebraMap r *
            (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U) from x)) =
          (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (ι Z₀ ⁻¹ᵁ U)) from
            (Scheme.TwoAffineOpenCover.algebraOfHom (ιI Z₀ I ≫ π) ((ιI Z₀ I) ⁻¹ᵁ U)).algebraMap r) *
            I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) x
        rw [map_mul]
        congr 1
        rw [← appLE_algebraMap (π := π) (ι Z₀) U r, ← appLE_comp_apply]
        exact appLE_algebraMap (π := π) (ιI Z₀ I) U r }
  app_smul U a x := by
    show I.subschemeι.app _ ((ι Z₀).appLE U (ι Z₀ ⁻¹ᵁ U) le_rfl a * (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U) from x)) =
      (show Γ(I.subscheme, I.subschemeι ⁻¹ᵁ (ι Z₀ ⁻¹ᵁ U)) from (ιI Z₀ I).appLE U ((ιI Z₀ I) ⁻¹ᵁ U) le_rfl a) *
        I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) x
    rw [map_mul, appLE_comp_apply]
  naturality {U U'} h := by
    refine LinearMap.ext fun x => ?_
    have := CategoryTheory.ConcreteCategory.congr_hom
      (I.subschemeι.naturality (homOfLE ((Opens.map (ι Z₀).base).monotone h)).op) (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U') from x)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
    exact this

theorem rho_app (U : V.Opens) (x : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U)) :
    (rho π Z₀ I).app U (show (OZ π Z₀).obj U from x) =
      (show (IdealSubschemeStructureModule π Z₀ I).obj U from I.subschemeι.app (ι Z₀ ⁻¹ᵁ U) x) := rfl

noncomputable abbrev KI : OModulePresheaf π := ker (rho π Z₀ I)

noncomputable def sesI : AffSES (KI π Z₀ I) (OZ π Z₀) (IdealSubschemeStructureModule π Z₀ I) where
  inc := (kerImSES (rho π Z₀ I)).inc.toAffHom
  proj := (rho π Z₀ I).toAffHom
  injective _ := Subtype.val_injective
  surjective U := I.subschemeι_app_surjective (W Z₀ U)
  exact _ := Submodule.range_subtype _

theorem mem_idealKernelModule_iff (U : V.affineOpens) (x : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) :
    (show (OZ π Z₀).obj U.1 from x) ∈ LinearMap.ker ((rho π Z₀ I).app U.1) ↔ x ∈ I.ideal (W Z₀ U) := by
  rw [LinearMap.mem_ker, ← I.ker_subschemeι_app (W Z₀ U)]
  exact Iff.rfl

@[reducible] noncomputable def subschemeSectionsAlgebra (U : V.affineOpens) : Algebra Γ(V, U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) :=
  ((ι Z₀).app U.1).hom.toAlgebra

noncomputable def kappa (U : V.affineOpens) :
    letI := subschemeSectionsAlgebra Z₀ U
    (KI π Z₀ I).obj U.1 ≃ₗ[Γ(V, U.1)] ↥(I.ideal (W Z₀ U)) :=
  letI := subschemeSectionsAlgebra Z₀ U
  { toFun := fun x => ⟨(show (OZ π Z₀).obj U.1 from x.1), (mem_idealKernelModule_iff π Z₀ I U x.1).mp x.2⟩
    invFun := fun y => ⟨(show (OZ π Z₀).obj U.1 from y.1), (mem_idealKernelModule_iff π Z₀ I U y.1).mpr y.2⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl
    map_add' := fun x y => rfl
    map_smul' := fun a x => by
      refine Subtype.ext ?_
      show (ι Z₀).appLE U.1 (ι Z₀ ⁻¹ᵁ U.1) le_rfl a * (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) from x.1) =
        (ι Z₀).app U.1 a * (show Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) from x.1)
      rw [appLE_rfl_apply] }

theorem kappa_coe (U : V.affineOpens) (x : (KI π Z₀ I).obj U.1) :
    ((kappa π Z₀ I U x : ↥(I.ideal (W Z₀ U))) : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) = (show (OZ π Z₀).obj U.1 from x.1) := rfl

theorem kappa_symm_coe (U : V.affineOpens) (y : ↥(I.ideal (W Z₀ U))) :
    (((kappa π Z₀ I U).symm y : (KI π Z₀ I).obj U.1).1 : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) = y.1 := rfl

theorem idealKernelModule_res_coe {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (x : (KI π Z₀ I).obj U'.1) :
    ((((KI π Z₀ I).res h x).1 : (OZ π Z₀).obj U.1) : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) =
      (ZZ Z₀).presheaf.map (homOfLE (W_le Z₀ h)).op ((x.1 : (OZ π Z₀).obj U'.1) : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U'.1)) := by
  show (ZZ Z₀).presheaf.map _ _ = _
  rw [Subsingleton.elim (homOfLE ((Opens.map (ι Z₀).base).monotone h)) (homOfLE (W_le Z₀ h))]
  rfl

theorem subschemeStructureModule_supportedIn_properties : (OZ π Z₀).IsCoherent ∧ (OZ π Z₀).IsQuasicoherent ∧
    (OZ π Z₀).SupportedIn ⟨Set.range (ι Z₀).base, (ι Z₀).isClosedEmbedding.isClosed_range⟩ :=
  isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (ι Z₀)

theorem idealSubschemeStructureModule_supportedIn_properties : (IdealSubschemeStructureModule π Z₀ I).IsCoherent ∧ (IdealSubschemeStructureModule π Z₀ I).IsQuasicoherent ∧
    (IdealSubschemeStructureModule π Z₀ I).SupportedIn ⟨Set.range (ιI Z₀ I).base, (ιI Z₀ I).isClosedEmbedding.isClosed_range⟩ :=
  isCoherent_isQuasicoherent_supportedIn_pushforwardUnit π (ιI Z₀ I)

theorem idealKernelModule_isCoherent_and_isQuasicoherent [IsProper π] : (KI π Z₀ I).IsCoherent ∧ (KI π Z₀ I).IsQuasicoherent := by
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian π
  exact ⟨isCoherent_ker (rho π Z₀ I) (subschemeStructureModule_supportedIn_properties π Z₀).1,
    isQuasicoherent_ker (rho π Z₀ I) (subschemeStructureModule_supportedIn_properties π Z₀).2.1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.1⟩

def YI : Closeds V := ⟨Set.range (ιI Z₀ I).base, (ιI Z₀ I).isClosedEmbedding.isClosed_range⟩

theorem range_ι : Set.range (ι Z₀).base = (Z₀ : Set V) := by
  have := (Scheme.IdealSheafData.vanishingIdeal Z₀).range_subschemeι
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact this

theorem idealSupport_le : YI Z₀ I ≤ Z₀ := by
  intro v hv
  obtain ⟨z, rfl⟩ := hv
  have : (ι Z₀).base (I.subschemeι.base z) ∈ Set.range (ι Z₀).base := ⟨_, rfl⟩
  rw [range_ι] at this
  exact this

theorem idealSupport_lt_of_isIntegral (hZint : IsIntegral (ZZ Z₀)) (hI : I ≠ ⊥) : YI Z₀ I < Z₀ := by
  haveI := hZint
  refine lt_of_le_of_ne (idealSupport_le Z₀ I) fun h => hI ?_
  rw [← Scheme.IdealSheafData.support_eq_top_iff]
  rw [eq_top_iff]
  intro z _
  have hz : (ι Z₀).base z ∈ (Z₀ : Set V) := by rw [← range_ι]; exact ⟨z, rfl⟩
  have hz' : (ι Z₀).base z ∈ (YI Z₀ I : Set V) := by rw [h]; exact hz
  obtain ⟨w, hw⟩ := hz'
  have hinj : Function.Injective (ι Z₀).base := (ι Z₀).isClosedEmbedding.injective
  have : I.subschemeι.base w = z := hinj hw
  rw [← this]
  have hmem : I.subschemeι.base w ∈ (I.support : Set (ZZ Z₀)) := by
    rw [← I.range_subschemeι]; exact ⟨w, rfl⟩
  exact hmem

theorem exists_affine_nonempty (hZ₀ : (Z₀ : Set V).Nonempty) : ∃ O : (ZZ Z₀).affineOpens, Nonempty O.1 := by
  obtain ⟨v, hv⟩ := hZ₀
  rw [← range_ι] at hv
  obtain ⟨z, rfl⟩ := hv
  obtain ⟨O, hO, hzO, -⟩ := Opens.isBasis_iff_nbhd.mp (ZZ Z₀).isBasis_affineOpens
    (show z ∈ (⊤ : (ZZ Z₀).Opens) from trivial)
  exact ⟨⟨O, hO⟩, ⟨⟨z, hzO⟩⟩⟩

theorem ne_bot_of_ideal_ne_bot (O : (ZZ Z₀).affineOpens) (h : I.ideal O ≠ ⊥) : I ≠ ⊥ := by
  rintro rfl
  exact h rfl

end Setup

section Theta

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)
variable (L : V.Modules) (hLi : Scheme.Modules.IsInvertible L)

attribute [local instance] subschemeSectionsAlgebra

noncomputable abbrev M : (ZZ Z₀).Modules := (Scheme.Modules.pullback (ι Z₀)).obj L

noncomputable def eta (U : V.Opens) (s : Γ(L, U)) : Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (ι Z₀)).unit.app L).app U s

theorem map_eta {U U' : V.Opens} (h : U ≤ U') (s : Γ(L, U')) :
    (M Z₀ L).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone h)).op (eta Z₀ L U' s) =
      eta Z₀ L U (L.presheaf.map (homOfLE h).op s) := by
  rw [Subsingleton.elim (homOfLE ((Opens.map (ι Z₀).base).monotone h)) ((Opens.map (ι Z₀).base).map (homOfLE h))]
  exact (PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction (ι Z₀)).unit.app L).val (homOfLE h).op s).symm

noncomputable def tau (n : ℕ) (U : V.affineOpens) :
    Γ(L.tensorPow n, U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1) :=
  LinearEquiv.ofBijective (TensorProduct.lift (Scheme.Modules.tensorSectionsBilin (L.tensorPow n) L U.1))
    (Scheme.Modules.IsInvertible.bijective_lift_tensorSectionsBilin
      (show Scheme.Modules.IsInvertible (L.tensorPow n) from ⟨locTriv_tensorPow L hLi.1 n⟩) hLi U)

theorem tau_tmul (n : ℕ) (U : V.affineOpens) (y : Γ(L.tensorPow n, U.1)) (s : Γ(L, U.1)) :
    tau L hLi n U (y ⊗ₜ s) = Scheme.Modules.tensorSections y s := by
  show TensorProduct.lift (Scheme.Modules.tensorSectionsBilin (L.tensorPow n) L U.1) (y ⊗ₜ s) = _
  rw [TensorProduct.lift.tmul, Scheme.Modules.tensorSectionsBilin_apply]

theorem map_tau_tmul (n : ℕ) {U U' : V.affineOpens} (h : U.1 ≤ U'.1) (y : Γ(L.tensorPow n, U'.1)) (s : Γ(L, U'.1)) :
    (L.tensorPow (n + 1)).presheaf.map (homOfLE h).op (tau L hLi n U' (y ⊗ₜ s)) =
      tau L hLi n U ((L.tensorPow n).presheaf.map (homOfLE h).op y ⊗ₜ L.presheaf.map (homOfLE h).op s) := by
  rw [tau_tmul, tau_tmul]
  exact Scheme.Modules.map_tensorSections (homOfLE h) y s

variable (I J : (ZZ Z₀).IdealSheafData)
  (e : ∀ O : (ZZ Z₀).affineOpens, ↥(I.ideal O) ⊗[Γ(ZZ Z₀, O.1)] Γ(M Z₀ L, O.1) ≃ₗ[Γ(ZZ Z₀, O.1)] ↥(J.ideal O))
  (β : ∀ U : V.affineOpens,
    Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ U.1))

noncomputable def twistIso (n : ℕ) (U : V.affineOpens) :
    ↥(I.ideal (W Z₀ U)) ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1) ≃ₗ[Γ(V, U.1)]
      ↥(J.ideal (W Z₀ U)) ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1) :=
  (TensorProduct.congr (LinearEquiv.refl _ _) (tau L hLi n U).symm).trans <|
  (TensorProduct.congr (LinearEquiv.refl _ _) (TensorProduct.comm _ _ _)).trans <|
  (TensorProduct.assoc Γ(V, U.1) _ _ _).symm.trans <|
  TensorProduct.congr
    ((((TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(V, U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)
        Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ↥(I.ideal (W Z₀ U)) Γ(L, U.1)).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) (β U))).trans (e (W Z₀ U))).restrictScalars Γ(V, U.1))
    (LinearEquiv.refl _ _)

theorem twistIso_tmul (n : ℕ) (U : V.affineOpens) (a : ↥(I.ideal (W Z₀ U))) (y : Γ(L.tensorPow n, U.1)) (s : Γ(L, U.1)) :
    twistIso Z₀ L hLi I J e β n U (a ⊗ₜ tau L hLi n U (y ⊗ₜ s)) = e (W Z₀ U) (a ⊗ₜ β U (1 ⊗ₜ s)) ⊗ₜ y := by
  simp only [twistIso, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    LinearEquiv.restrictScalars_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul]

noncomputable def Theta (n : ℕ) (U : V.affineOpens) :
    ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U.1 ≃ₗ[Γ(V, U.1)] ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
  (TensorProduct.congr (kappa π Z₀ I U) (LinearEquiv.refl Γ(V, U.1) Γ(L.tensorPow (n + 1), U.1))).trans <|
  (twistIso Z₀ L hLi I J e β n U).trans
  (TensorProduct.congr (kappa π Z₀ J U) (LinearEquiv.refl Γ(V, U.1) Γ(L.tensorPow n, U.1))).symm

theorem Theta_tmul (n : ℕ) (U : V.affineOpens) (x : (KI π Z₀ I).obj U.1) (y : Γ(L.tensorPow n, U.1)) (s : Γ(L, U.1)) :
    Theta π Z₀ L hLi I J e β n U
        ((x ⊗ₜ[Γ(V, U.1)] tau L hLi n U (y ⊗ₜ s) : (KI π Z₀ I).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1))) =
      (((kappa π Z₀ J U).symm (e (W Z₀ U) (kappa π Z₀ I U x ⊗ₜ β U (1 ⊗ₜ s)))) ⊗ₜ[Γ(V, U.1)] y :
        (KI π Z₀ J).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1)) := by
  show (TensorProduct.congr (kappa π Z₀ J U) (LinearEquiv.refl Γ(V, U.1) Γ(L.tensorPow n, U.1))).symm
      (twistIso Z₀ L hLi I J e β n U (TensorProduct.congr (kappa π Z₀ I U) (LinearEquiv.refl _ _)
        (x ⊗ₜ[Γ(V, U.1)] tau L hLi n U (y ⊗ₜ s)))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, twistIso_tmul, TensorProduct.congr_symm_tmul,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply]

noncomputable def ThetaHom (n : ℕ)
    (henat : ∀ (O O' : (ZZ Z₀).affineOpens) (h : (O' : (ZZ Z₀).Opens) ≤ O) (a : ↥(I.ideal O)) (m : Γ(M Z₀ L, O)),
      (ZZ Z₀).presheaf.map (homOfLE h).op (e O (a ⊗ₜ m) : Γ(ZZ Z₀, O)) =
        e O' (⟨(ZZ Z₀).presheaf.map (homOfLE h).op a, I.ideal_le_comap_ideal h a.2⟩ ⊗ₜ
          (M Z₀ L).presheaf.map (homOfLE h).op m))
    (hβ : ∀ (U : V.affineOpens) (s : Γ(L, U.1)), β U (1 ⊗ₜ s) = eta Z₀ L U.1 s) :
    AffHom ((KI π Z₀ I).twist (L.tensorPow (n + 1))) ((KI π Z₀ J).twist (L.tensorPow n)) where
  app U :=
    { toFun := Theta π Z₀ L hLi I J e β n U
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t => map_smul (Theta π Z₀ L hLi I J e β n U)
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := map_smul (Theta π Z₀ L hLi I J e β n U) a t
  naturality {U U'} h := by
    refine LinearMap.ext fun t => ?_
    show Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h t) =
      ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U' t)

    set Φ : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1) → ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
      fun t => Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h t) with hΦ
    set Ψ : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1) → ((KI π Z₀ J).twist (L.tensorPow n)).obj U.1 :=
      fun t => ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U' t) with hΨ
    have hΦ0 : Φ 0 = 0 := by
      show Theta π Z₀ L hLi I J e β n U (((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h
        (0 : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U'.1)) = 0
      rw [map_zero, map_zero]
    have hΨ0 : Ψ 0 = 0 := by
      show ((KI π Z₀ J).twist (L.tensorPow n)).res h (Theta π Z₀ L hLi I J e β n U'
        (0 : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).obj U'.1)) = 0
      rw [map_zero, map_zero]
    have hΦa : ∀ a b, Φ (a + b) = Φ a + Φ b := fun a b => by
      simp only [hΦ]
      erw [LinearMap.map_add, LinearEquiv.map_add]
    have hΨa : ∀ a b, Ψ (a + b) = Ψ a + Ψ b := fun a b => by
      simp only [hΨ]
      erw [LinearEquiv.map_add, LinearMap.map_add]
    suffices H : ∀ t' : (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1), Φ t' = Ψ t' from H t
    intro t'
    induction t' using TensorProduct.induction_on with
    | zero => rw [hΦ0, hΨ0]
    | add a b ha hb => rw [hΦa, hΨa, ha, hb]
    | tmul x m =>
      obtain ⟨w, rfl⟩ := (tau L hLi n U').surjective m
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, TensorProduct.tmul_zero, hΦ0, hΨ0]
      | add a b ha hb => rw [map_add, TensorProduct.tmul_add, hΦa, hΨa, ha, hb]
      | tmul y s =>
        simp only [hΦ, hΨ]

        rw [Theta_tmul]

        have eL : ((KI π Z₀ I).twist (L.tensorPow (n + 1))).res h
              ((x ⊗ₜ[Γ(V, U'.1)] tau L hLi n U' (y ⊗ₜ s) :
                (KI π Z₀ I).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow (n + 1), U'.1))) =
            (((KI π Z₀ I).res h x) ⊗ₜ[Γ(V, U.1)]
              (L.tensorPow (n + 1)).presheaf.map (homOfLE h).op (tau L hLi n U' (y ⊗ₜ s)) :
                (KI π Z₀ I).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow (n + 1), U.1)) := rfl
        rw [eL, map_tau_tmul, Theta_tmul]

        have eR : ((KI π Z₀ J).twist (L.tensorPow n)).res h
              ((((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s)))) ⊗ₜ[Γ(V, U'.1)] y :
                (KI π Z₀ J).obj U'.1 ⊗[Γ(V, U'.1)] Γ(L.tensorPow n, U'.1))) =
            (((KI π Z₀ J).res h ((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s))))) ⊗ₜ[Γ(V, U.1)]
              (L.tensorPow n).presheaf.map (homOfLE h).op y :
                (KI π Z₀ J).obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1)) := rfl
        rw [eR]
        congr 1
        refine Subtype.ext ?_
        have e1 := idealKernelModule_res_coe π Z₀ J h ((kappa π Z₀ J U').symm (e (W Z₀ U') (kappa π Z₀ I U' x ⊗ₜ β U' (1 ⊗ₜ s))))
        have e2 := kappa_symm_coe π Z₀ J U (e (W Z₀ U) (kappa π Z₀ I U ((KI π Z₀ I).res h x) ⊗ₜ
          β U (1 ⊗ₜ L.presheaf.map (homOfLE h).op s)))
        refine Eq.symm (e1.trans (Eq.trans ?_ e2.symm))
        rw [kappa_symm_coe, henat (W Z₀ U') (W Z₀ U) (W_le Z₀ h), hβ, hβ, map_eta]
        have ex : (⟨(ZZ Z₀).presheaf.map (homOfLE (W_le Z₀ h)).op ((kappa π Z₀ I U' x : ↥(I.ideal (W Z₀ U'))) :
              Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U'.1)), I.ideal_le_comap_ideal (W_le Z₀ h) (kappa π Z₀ I U' x).2⟩ :
              ↥(I.ideal (W Z₀ U))) = kappa π Z₀ I U ((KI π Z₀ I).res h x) :=
          Subtype.ext (idealKernelModule_res_coe π Z₀ I h x).symm
        rw [ex]

theorem ThetaHom_bijective (n : ℕ) (henat) (hβ) (U : V.affineOpens) :
    Function.Bijective ((ThetaHom π Z₀ L hLi I J e β n henat hβ).app U) :=
  (Theta π Z₀ L hLi I J e β n U).bijective

end Theta

section SupportBot

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (K : V.OrderedAffineCover)

theorem eulerChar_eq_zero_of_supportedIn_bot [IsSeparated π] (F : OModulePresheaf π) (hF : F.SupportedIn ⊥) :
    F.eulerChar K = 0 := by
  have hsub : ∀ U : V.affineOpens, Subsingleton (F.obj U.1) := fun U =>
    hF U (by rw [Closeds.coe_bot, Set.inter_empty])
  have hco : ∀ i, Subsingleton (F.cochain K i) := fun i => by
    haveI : ∀ s : K.Idx i, Subsingleton (F.obj (K.inter s)) := fun s => hsub (K.affineInter π s)
    infer_instance
  have hrk : ∀ i, F.cechFinrank K i = 0 := by
    intro i
    cases i with
    | zero =>
      haveI := hco 0
      rw [cechFinrank_zero]
      exact Module.finrank_zero_of_subsingleton
    | succ j =>
      haveI := hco (j + 1)
      haveI : Subsingleton (F.HSucc K j) := (Submodule.Quotient.mk_surjective _).subsingleton
      rw [cechFinrank_succ]
      exact Module.finrank_zero_of_subsingleton
  rw [eulerChar_def]
  exact Finset.sum_eq_zero fun i _ => by rw [hrk i, Nat.cast_zero, mul_zero]

theorem notMem_support_of_ideal_eq_top {X : Scheme.{u}} (I : X.IdealSheafData) (O : X.affineOpens) {z : X}
    (hz : z ∈ O.1) (h : I.ideal O = ⊤) : z ∉ I.support := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hz, h, Submodule.top_coe, Scheme.zeroLocus_univ]
  exact fun h' => h' hz

end SupportBot

section Section

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) (Z₀ : Closeds V)
variable (L : V.Modules) (hLi : Scheme.Modules.IsInvertible L)

attribute [local instance] subschemeSectionsAlgebra

noncomputable abbrev sU (s₀ : Γ(L, ⊤)) (U : V.Opens) : Γ(L, U) := L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₀

theorem bijective_smul_eta (s₀ : Γ(L, ⊤)) (U : V.affineOpens) (hfr : Scheme.Modules.IsFrameOn s₀ U.1)
    (β : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ U.1))
    (hβ : ∀ y : Γ(L, U.1), β (1 ⊗ₜ y) = eta Z₀ L U.1 y) :
    Function.Bijective fun b : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) => b • eta Z₀ L U.1 (sU L s₀ U.1) := by
  have hb : Function.Bijective fun g : Γ(V, U.1) => g • sU L s₀ U.1 := hfr.bijective le_top le_rfl
  let θ : Γ(V, U.1) ≃ₗ[Γ(V, U.1)] Γ(L, U.1) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(V, U.1) Γ(L, U.1) (sU L s₀ U.1)) hb
  let Λ : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ≃ₗ[Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ U.1) :=
    (TensorProduct.AlgebraTensorModule.rid Γ(V, U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) θ ≪≫ₗ β
  have hΛ : ∀ b, Λ b = b • eta Z₀ L U.1 (sU L s₀ U.1) := by
    intro b
    show β (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) θ
      ((TensorProduct.AlgebraTensorModule.rid Γ(V, U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)).symm b)) = _
    rw [TensorProduct.AlgebraTensorModule.rid_symm_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
      LinearEquiv.refl_apply, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, one_smul,
      show (b ⊗ₜ[Γ(V, U.1)] sU L s₀ U.1 : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1)) =
          b • ((1 : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) ⊗ₜ[Γ(V, U.1)] sU L s₀ U.1) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, hβ]
  have hfun : (fun b : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) => b • eta Z₀ L U.1 (sU L s₀ U.1)) = Λ := funext fun b => (hΛ b).symm
  rw [hfun]
  exact Λ.bijective

theorem exists_affine_disjoint (C : Closeds V) (z : ZZ Z₀) (hz : (ι Z₀).base z ∉ C) :
    ∃ U : V.affineOpens, (ι Z₀).base z ∈ U.1 ∧ Disjoint (U.1 : Set V) C := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, hUc⟩ :=
    V.isBasis_affineOpens.exists_subset_of_mem_open (show (ι Z₀).base z ∈ ((C : Set V)ᶜ) from hz)
      C.isClosed.isOpen_compl
  exact ⟨⟨U, hU⟩, hzU, Set.subset_compl_iff_disjoint_right.mp hUc⟩

end Section

section Main

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
  (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
  (s : 𝟙_ V.Modules ⟶ L)
  (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
  (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
  (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support)

attribute [local instance] subschemeSectionsAlgebra

include hL hZ₀ hint hs in
theorem main :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((OZ π Z₀).twist (L.tensorPow (n + 1))).eulerChar K - ((OZ π Z₀).twist (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K := by
  haveI : IsIntegral (ZZ Z₀) := hint
  have hLi : Scheme.Modules.IsInvertible L := ⟨hL⟩
  have hM : Scheme.Modules.IsInvertible (M Z₀ L) := hLi.pullback (ι Z₀)

  set C : Closeds V := (Scheme.Modules.zeroSchemeIdeal s).support with hC
  set s₀ : Γ(L, ⊤) := s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) with hs₀
  have hframe : ∀ U : V.Opens, Disjoint (U : Set V) C → Scheme.Modules.IsFrameOn s₀ U := fun U hU =>
    hLi.isFrameOn_app_of_disjoint_support_zeroSchemeIdeal s U hU
  set σ : Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ ⊤) := eta Z₀ L ⊤ s₀ with hσdef
  have eta_sU : ∀ U : V.Opens,
      eta Z₀ L U (sU L s₀ U) = (M Z₀ L).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone le_top)).op σ :=
    fun U => (map_eta Z₀ L (le_top : U ≤ ⊤) s₀).symm

  have hβ' : ∀ U : V.affineOpens,
      ∃ βU : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) ⊗[Γ(V, U.1)] Γ(L, U.1) ≃ₗ[Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)] Γ(M Z₀ L, ι Z₀ ⁻¹ᵁ U.1),
        ∀ y : Γ(L, U.1), βU (1 ⊗ₜ y) = eta Z₀ L U.1 y := fun U =>
    Scheme.Modules.IsInvertible.exists_baseChange_sections_linearEquiv_pullback (ι Z₀) hLi U.1 U.2 (W Z₀ U).2
  choose β hβ using hβ'

  have keyA : ∀ z : ZZ Z₀, (ι Z₀).base z ∉ C → ∃ U : V.affineOpens, (ι Z₀).base z ∈ U.1 ∧
      Function.Bijective fun b : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ := by
    intro z hz
    obtain ⟨U, hzU, hUC⟩ := exists_affine_disjoint Z₀ C z hz
    refine ⟨U, hzU, ?_⟩
    rw [← eta_sU]
    exact bijective_smul_eta Z₀ L s₀ U (hframe U.1 hUC) (β U) (hβ U)

  obtain ⟨v, hvZ, hvC⟩ := Set.not_subset.mp hs
  have hvr : v ∈ Set.range (ι Z₀).base := by rw [range_ι]; exact hvZ
  obtain ⟨z₁, rfl⟩ := hvr
  have hσ : σ ≠ 0 := by
    intro hσ0
    obtain ⟨U, hzU, hbij⟩ := keyA z₁ hvC
    haveI : Nonempty ((ι Z₀ ⁻¹ᵁ U.1 : (ZZ Z₀).Opens) : Scheme.{u}) := ⟨⟨z₁, hzU⟩⟩
    have h01 := hbij.1 (show (fun b : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ) 0 =
      (fun b : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1) =>
        b • (M Z₀ L).presheaf.map (homOfLE ((Opens.map (ι Z₀).base).monotone (le_top : U.1 ≤ ⊤))).op σ) 1 by
      simp only [hσ0, map_zero, smul_zero])
    exact zero_ne_one h01

  obtain ⟨φ₀, hφ₀res, hφ₀lin, hφ₀inj⟩ :=
    Scheme.Modules.IsInvertible.exists_functionField_presentation (M Z₀ L) hM
  haveI hneT : Nonempty ((ι Z₀ ⁻¹ᵁ (⊤ : V.Opens) : (ZZ Z₀).Opens) : Scheme.{u}) := ⟨⟨z₁, trivial⟩⟩
  set c : (ZZ Z₀).functionField := φ₀ (ι Z₀ ⁻¹ᵁ ⊤) σ with hcdef
  have hc : c ≠ 0 := fun h => hσ ((injective_iff_map_eq_zero (φ₀ (ι Z₀ ⁻¹ᵁ ⊤))).mp (hφ₀inj _ hneT) σ h)
  let φ : ∀ O : (ZZ Z₀).Opens, Γ(M Z₀ L, O) →+ ((ZZ Z₀).functionField : Type u) := fun O =>
    (AddMonoidHom.mulLeft c⁻¹).comp (φ₀ O)
  have φ_apply : ∀ (O : (ZZ Z₀).Opens) (m : Γ(M Z₀ L, O)), φ O m = c⁻¹ * φ₀ O m := fun O m => rfl
  have hφres : ∀ (O O' : (ZZ Z₀).Opens) (h : O' ≤ O), Nonempty O' →
      ∀ m : Γ(M Z₀ L, O), φ O' ((M Z₀ L).presheaf.map (homOfLE h).op m) = φ O m := fun O O' h hO' m => by
    rw [φ_apply, φ_apply, hφ₀res O O' h hO' m]
  have hφlin : ∀ (O : (ZZ Z₀).Opens) [Nonempty O] (a : Γ(ZZ Z₀, O)) (m : Γ(M Z₀ L, O)),
      φ O (a • m) = algebraMap Γ(ZZ Z₀, O) (ZZ Z₀).functionField a * φ O m := fun O _ a m => by
    rw [φ_apply, φ_apply, hφ₀lin O a m]; ring
  have hφinj : ∀ O : (ZZ Z₀).Opens, Nonempty O → Function.Injective (φ O) := fun O hO x y hxy => by
    rw [φ_apply, φ_apply] at hxy
    exact hφ₀inj O hO (mul_left_cancel₀ (inv_ne_zero hc) hxy)
  have hφσ : φ (ι Z₀ ⁻¹ᵁ ⊤) σ = 1 := by rw [φ_apply, ← hcdef, inv_mul_cancel₀ hc]
  have hφσ' : ∀ (O : (ZZ Z₀).Opens) (h : O ≤ ι Z₀ ⁻¹ᵁ ⊤), Nonempty O →
      φ O ((M Z₀ L).presheaf.map (homOfLE h).op σ) = 1 := fun O h hO => by rw [hφres _ O h hO σ, hφσ]

  obtain ⟨I, J, e, hIchar, hIJ, hemul, henat⟩ :=
    Scheme.Modules.IsInvertible.exists_idealSheafData_tensor_linearEquiv_of_presentation (M Z₀ L) hM φ
      ⟨hφres, fun O _ a m => hφlin O a m, hφinj⟩
  have hinjO : ∀ (O : (ZZ Z₀).Opens) [Nonempty O],
      Function.Injective (algebraMap Γ(ZZ Z₀, O) (ZZ Z₀).functionField) := fun O _ =>
    (ZZ Z₀).germToFunctionField_injective O

  have keyC : ∀ z : ZZ Z₀, z ∉ J.support := by
    intro z
    obtain ⟨Ut, t, hzUt, ht⟩ := hM.exists_isFrameOn z
    obtain ⟨_, ⟨O, hO, rfl⟩, hzO, hOU⟩ := (ZZ Z₀).isBasis_affineOpens.exists_subset_of_mem_open hzUt Ut.isOpen
    haveI hOne : Nonempty (O : Scheme.{u}) := ⟨⟨z, hzO⟩⟩
    set tO : Γ(M Z₀ L, O) := (M Z₀ L).presheaf.map (homOfLE hOU).op t with htO
    have hbij : Function.Bijective fun g : Γ(ZZ Z₀, O) => g • tO := ht.bijective hOU hOU
    have hOT : O ≤ ι Z₀ ⁻¹ᵁ ⊤ := fun _ _ => trivial
    obtain ⟨f, hf⟩ := hbij.2 ((M Z₀ L).presheaf.map (homOfLE hOT).op σ)
    have hft : algebraMap Γ(ZZ Z₀, O) (ZZ Z₀).functionField f * φ O tO = 1 := by
      rw [← hφlin O f tO, show f • tO = (M Z₀ L).presheaf.map (homOfLE hOT).op σ from hf, hφσ' O hOT hOne]
    have hfI : f ∈ I.ideal ⟨O, hO⟩ := by
      rw [hIchar ⟨O, hO⟩ f]
      intro m
      obtain ⟨g, rfl⟩ := hbij.2 m
      refine ⟨g, ?_⟩
      show _ = _ * φ O (g • tO)
      rw [hφlin O g tO, ← mul_assoc, mul_comm (algebraMap _ _ f), mul_assoc, hft, mul_one]
    have h1 : ((e ⟨O, hO⟩ (⟨f, hfI⟩ ⊗ₜ tO) : ↥(J.ideal ⟨O, hO⟩)) : Γ(ZZ Z₀, O)) = 1 := by
      apply hinjO O
      rw [hemul ⟨O, hO⟩ ⟨f, hfI⟩ tO, map_one]
      exact hft
    have hJtop : J.ideal ⟨O, hO⟩ = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← h1]
      exact (e ⟨O, hO⟩ (⟨f, hfI⟩ ⊗ₜ tO)).2
    exact notMem_support_of_ideal_eq_top J ⟨O, hO⟩ hzO hJtop

  have keyD : ∀ z : ZZ Z₀, (ι Z₀).base z ∉ C → z ∉ I.support := by
    intro z hz
    obtain ⟨U, hzU, hbij⟩ := keyA z hz
    haveI hWne : Nonempty ((ι Z₀ ⁻¹ᵁ U.1 : (ZZ Z₀).Opens) : Scheme.{u}) := ⟨⟨z, hzU⟩⟩
    have hWT : ι Z₀ ⁻¹ᵁ U.1 ≤ ι Z₀ ⁻¹ᵁ ⊤ := (Opens.map (ι Z₀).base).monotone le_top
    have h1I : (1 : Γ(ZZ Z₀, ι Z₀ ⁻¹ᵁ U.1)) ∈ I.ideal (W Z₀ U) := by
      rw [hIchar (W Z₀ U) 1]
      intro m
      obtain ⟨b, rfl⟩ := hbij.2 m
      refine ⟨b, ?_⟩
      show _ = _ * φ (ι Z₀ ⁻¹ᵁ U.1) (b • (M Z₀ L).presheaf.map (homOfLE hWT).op σ)
      rw [hφlin _ b, hφσ' _ hWT hWne, mul_one, map_one, one_mul]
    exact notMem_support_of_ideal_eq_top I (W Z₀ U) hzU ((Ideal.eq_top_iff_one _).mpr h1I)

  obtain ⟨O, hO⟩ := exists_affine_nonempty Z₀ hZ₀
  have hI : I ≠ ⊥ := ne_bot_of_ideal_ne_bot Z₀ I O (hIJ O hO).1
  have hYsub : ((YI Z₀ I : Closeds V) : Set V) ⊆ C := by
    rintro y ⟨w, rfl⟩
    by_contra hy
    have hw : I.subschemeι.base w ∈ (I.support : Set (ZZ Z₀)) := by
      rw [← I.range_subschemeι]; exact ⟨w, rfl⟩
    exact keyD (I.subschemeι.base w) hy hw
  have hYJ : YI Z₀ J = ⊥ := by
    refine SetLike.ext' (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro y ⟨w, rfl⟩
    have hw : J.subschemeι.base w ∈ (J.support : Set (ZZ Z₀)) := by
      rw [← J.range_subschemeι]; exact ⟨w, rfl⟩
    exact keyC _ hw
  have hGJ : ∀ n : ℕ, ((IdealSubschemeStructureModule π Z₀ J).twist (L.tensorPow n)).eulerChar K = 0 := fun n => by
    refine eulerChar_eq_zero_of_supportedIn_bot π K _ ?_
    have hsupp : (IdealSubschemeStructureModule π Z₀ J).SupportedIn (YI Z₀ J) := (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).2.2
    rw [hYJ] at hsupp
    exact ((IdealSubschemeStructureModule π Z₀ J).isQuasicoherent_isCoherent_supportedIn_tensor (ofModules π (L.tensorPow n))).2.2 ⊥
      (Or.inl hsupp)
  refine ⟨YI Z₀ I, IdealSubschemeStructureModule π Z₀ I, idealSupport_lt_of_isIntegral Z₀ I hint hI, hYsub,
    (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).1, (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.1, (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.2, fun n => ?_⟩

  have h1 := eulerChar_twist_add π K L hL (sesI π Z₀ I) (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ I).1 (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ I).2
    (subschemeStructureModule_supportedIn_properties π Z₀).1 (subschemeStructureModule_supportedIn_properties π Z₀).2.1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ I).2.1 (n + 1)
  have h2 := eulerChar_twist_add π K L hL (sesI π Z₀ J) (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ J).1 (idealKernelModule_isCoherent_and_isQuasicoherent π Z₀ J).2
    (subschemeStructureModule_supportedIn_properties π Z₀).1 (subschemeStructureModule_supportedIn_properties π Z₀).2.1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).1 (idealSubschemeStructureModule_supportedIn_properties π Z₀ J).2.1 n
  have h3 := eulerChar_eq_of_bijective π K (ThetaHom π Z₀ L hLi I J e β n henat hβ)
    (ThetaHom_bijective π Z₀ L hLi I J e β n henat hβ)
  have h4 := hGJ n
  omega

end Main

end SectionTwistStep

theorem solution
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (s : 𝟙_ V.Modules ⟶ L)
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K :=
  SectionTwistStep.main π K L hL s Z₀ hZ₀ hint hs
end S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.OModulePresheaf.exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (s : 𝟙_ V.Modules ⟶ L)
    (Z₀ : Closeds V) (hZ₀ : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (hs : ¬ (Z₀ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support) :
    ∃ (Y₁ : Closeds V) (G₁ : OModulePresheaf π),
      Y₁ < Z₀ ∧ (Y₁ : Set V) ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∧
      G₁.IsCoherent ∧ G₁.IsQuasicoherent ∧ G₁.SupportedIn Y₁ ∧
      ∀ n : ℕ,
        ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow (n + 1))).eulerChar K -
          ((OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι).twist
              (L.tensorPow n)).eulerChar K =
        (G₁.twist (L.tensorPow (n + 1))).eulerChar K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial TopologicalSpace"
open scoped TensorProduct

namespace SectionVanishing

def ext (f : ℕ → ℚ) (Q : ℤ → ℚ) : ℤ → ℚ := fun m =>
  if 0 ≤ m then f m.toNat else f 0 - ∑ i ∈ Finset.range (-m).toNat, Q (-(i + 1 : ℕ))

theorem ext_natCast (f : ℕ → ℚ) (Q : ℤ → ℚ) (n : ℕ) : ext f Q n = f n := by
  simp [ext]

theorem ext_neg_succ (f : ℕ → ℚ) (Q : ℤ → ℚ) (j : ℕ) :
    ext f Q (-(j + 1 : ℕ)) = f 0 - ∑ i ∈ Finset.range (j + 1), Q (-(i + 1 : ℕ)) := by
  have h : ¬ (0 : ℤ) ≤ -(j + 1 : ℕ) := by omega
  simp only [ext, if_neg h, neg_neg, Int.toNat_natCast]

theorem fwdDiff_ext (f : ℕ → ℚ) (Q : ℤ → ℚ) (hf : ∀ n : ℕ, f (n + 1) - f n = Q n) (m : ℤ) :
    fwdDiff (1 : ℤ) (ext f Q) m = Q m := by
  rw [fwdDiff]
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, ext_natCast, ext_natCast]
    exact hf n
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j + 1 : ℕ) := ⟨(-m - 1).toNat, by omega⟩
    cases j with
    | zero =>
      have h0 : (-((0 + 1 : ℕ) : ℤ) + 1) = ((0 : ℕ) : ℤ) := by norm_num
      rw [h0, ext_natCast, ext_neg_succ, Finset.sum_range_one]
      push_cast
      abel
    | succ j =>
      have h1 : (-((j + 1 + 1 : ℕ) : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, ext_neg_succ, ext_neg_succ, Finset.sum_range_succ _ (j + 1)]
      push_cast
      ring

theorem poly_of_delta (f : ℕ → ℚ) (q : ℚ[X]) (e : ℕ) (hq : q.degree < e)
    (hf : ∀ n : ℕ, f (n + 1) - f n = q.eval (n : ℚ)) :
    ∃ p : ℚ[X], p.degree < (e + 1 : ℕ) ∧ ∀ n : ℕ, f n = p.eval (n : ℚ) := by
  set F : ℤ → ℚ := ext f (fun m => q.eval (m : ℚ)) with hF
  have hΔ : ∀ m : ℤ, fwdDiff (1 : ℤ) F m = q.eval (m : ℚ) := fun m => fwdDiff_ext f (fun m => q.eval (m : ℚ)) hf m
  have hvan : ∀ m : ℤ, (fwdDiff (1 : ℤ))^[e + 1] F m = 0 := by
    intro m
    rw [Function.iterate_succ_apply, show fwdDiff (1 : ℤ) F = fun m : ℤ => q.eval (m : ℚ) from funext hΔ]
    cases e with
    | zero =>
      have hq0 : q = 0 := by
        by_contra h
        rw [Nat.cast_zero] at hq
        exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt (n := 0) h).mpr hq)
      simp [hq0]
    | succ e =>
      refine (fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le
        (fun m : ℤ => q.eval (m : ℚ)) e).mpr ⟨q, ?_, fun _ => rfl⟩ m
      by_cases h : q = 0
      · simp [h]
      · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).mpr hq)
  obtain ⟨p, hp, hpF⟩ := (fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le F e).mp hvan
  refine ⟨p, ?_, fun n => ?_⟩
  · by_cases h : p = 0
    · simp [h]
    · exact (natDegree_lt_iff_degree_lt h).mp (Nat.lt_succ_iff.mpr hp)
  · have := hpF n
    rw [hF, ext_natCast] at this
    exact_mod_cast this

section ZeroLoci

variable {V : Scheme.{u}} {L : V.Modules} {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))

def zl (J : Finset (Fin r)) : Set V := ⋂ i ∈ J, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V)

theorem commonZeroLocus_eq_inter_erase {J : Finset (Fin r)} {i : Fin r} (hi : i ∈ J) :
    zl s J = ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) ∩ zl s (J.erase i) := by
  classical
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [zl, zl, Finset.set_biInter_insert]

theorem commonZeroLocus_empty : zl s ∅ = Set.univ := by
  simp [zl]

theorem commonZeroLocus_univ : zl s Finset.univ = ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) := by
  simp [zl]

end ZeroLoci

section AuxiliaryLemmas₂

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
variable (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))

noncomputable def chi (G : OModulePresheaf π) (n : ℕ) : ℤ := (G.twist (L.tensorPow n)).eulerChar K

include hL in
theorem locTriv_tensorPow (n : ℕ) : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj (L.tensorPow n) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) := by
  suffices h : Scheme.Modules.IsInvertible (L.tensorPow n) from h.1
  induction n with
  | zero => exact Scheme.Modules.isInvertible_unit V
  | succ n ih => exact ih.tensor ⟨hL⟩

include hL in
theorem good_twist (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent) (n : ℕ) :
    (G.twist (L.tensorPow n)).IsCoherent ∧ (G.twist (L.tensorPow n)).IsQuasicoherent :=
  ⟨(G.isQuasicoherent_isCoherent_supportedIn_tensor (OModulePresheaf.ofModules π (L.tensorPow n))).2.1 hc
      (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial π _ (locTriv_tensorPow L hL n)),
    (G.isQuasicoherent_isCoherent_supportedIn_tensor (OModulePresheaf.ofModules π (L.tensorPow n))).1 hq
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial π _ (locTriv_tensorPow L hL n))⟩

include hL in
theorem cechFinite_twist [IsProper π] (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent) (n : ℕ) :
    (G.twist (L.tensorPow n)).CechFinite K :=
  (G.twist (L.tensorPow n)).cechFinite_of_isProper (good_twist π L hL G hc hq n).1 (good_twist π L hL G hc hq n).2 K

include hL in
theorem flat_sections (n : ℕ) (U : V.affineOpens) :
    Module.Flat Γ(V, U.1) ((OModulePresheaf.ofModules π (L.tensorPow n)).obj U.1) := by
  haveI := Scheme.Modules.projective_sections_of_locallyTrivial (L.tensorPow n) (locTriv_tensorPow L hL n) U
  show Module.Flat Γ(V, U.1) Γ(L.tensorPow n, U.1)
  exact Module.Flat.of_projective

include hL in

theorem chi_add [IsProper π] {G₁ G₂ G₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES G₁ G₂ G₃)
    (h₁c : G₁.IsCoherent) (h₁q : G₁.IsQuasicoherent) (h₂c : G₂.IsCoherent) (h₂q : G₂.IsQuasicoherent)
    (h₃c : G₃.IsCoherent) (h₃q : G₃.IsQuasicoherent) (n : ℕ) :
    chi π K L G₂ n = chi π K L G₁ n + chi π K L G₃ n := by
  obtain ⟨S', -⟩ := OModulePresheaf.exists_affSES_tensor_of_flat S (OModulePresheaf.ofModules π (L.tensorPow n))
    (flat_sections π L hL n)
  exact OModulePresheaf.eulerChar_eq_add_of_affSES S' K (cechFinite_twist π K L hL G₁ h₁c h₁q n)
    (cechFinite_twist π K L hL G₂ h₂c h₂q n) (cechFinite_twist π K L hL G₃ h₃c h₃q n)

theorem eulerChar_eq_zero_of_subsingleton [IsSeparated π] (G : OModulePresheaf π)
    (hG : ∀ U : V.affineOpens, Subsingleton (G.obj U.1)) : G.eulerChar K = 0 := by
  have hco : ∀ i, Subsingleton (G.cochain K i) := fun i => by
    haveI : ∀ t : K.Idx i, Subsingleton (G.obj (K.inter t)) := fun t => hG (K.affineInter π t)
    infer_instance
  have hcf : ∀ i, G.cechFinrank K i = 0 := by
    intro i
    cases i with
    | zero =>
      haveI := hco 0
      haveI : Subsingleton (G.H0 K) := inferInstance
      exact Module.finrank_zero_of_subsingleton
    | succ j =>
      haveI := hco (j + 1)
      haveI : Subsingleton (G.HSucc K j) := inferInstance
      exact Module.finrank_zero_of_subsingleton
  rw [OModulePresheaf.eulerChar_def]
  exact Finset.sum_eq_zero fun i _ => by rw [hcf i]; simp

theorem chi_eq_zero_of_subsingleton [IsSeparated π] (G : OModulePresheaf π)
    (hG : ∀ U : V.affineOpens, Subsingleton (G.obj U.1)) (n : ℕ) : chi π K L G n = 0 := by
  refine eulerChar_eq_zero_of_subsingleton π K _ fun U => ?_
  haveI := hG U
  show Subsingleton (G.obj U.1 ⊗[Γ(V, U.1)] Γ(L.tensorPow n, U.1))
  infer_instance

end AuxiliaryLemmas₂

section Inputs

variable {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
variable (K : V.OrderedAffineCover) (L : V.Modules)
  (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
  {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))

def P (J : Finset (Fin r)) (G : OModulePresheaf π) : Prop :=
  ∃ p : ℚ[X], p.degree < (J.card : ℕ) ∧ ∀ n : ℕ, (chi π K L G n : ℚ) = p.eval (n : ℚ)

def Q (Y : Closeds V) (G : OModulePresheaf π) : Prop :=
  ∀ J : Finset (Fin r), (Y : Set V) ∩ zl s J = ∅ → P π K L J G

theorem Q_zero [IsSeparated π] (Y : Closeds V) (G : OModulePresheaf π)
    (hG : ∀ U : V.affineOpens, Subsingleton (G.obj U.1)) : Q π K L s Y G := fun J _ =>
  ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun n => by
    rw [chi_eq_zero_of_subsingleton π K L G hG n, eval_zero]; simp⟩

theorem Q_mono (Y Y' : Closeds V) (G : OModulePresheaf π) (h : Y' ≤ Y) (hQ : Q π K L s Y' G) : Q π K L s Y G :=
  fun J hJ => hQ J (Set.eq_empty_of_subset_empty (fun _ hx => hJ ▸ ⟨h hx.1, hx.2⟩))

include hL in
theorem Q_ext [IsProper π] (Y : Closeds V) (G₁ G₂ G₃ : OModulePresheaf π)
    (hS : Nonempty (OModulePresheaf.AffSES G₁ G₂ G₃))
    (h₁c : G₁.IsCoherent) (h₁q : G₁.IsQuasicoherent) (h₂c : G₂.IsCoherent) (h₂q : G₂.IsQuasicoherent)
    (h₃c : G₃.IsCoherent) (h₃q : G₃.IsQuasicoherent) :
    (Q π K L s Y G₁ → Q π K L s Y G₃ → Q π K L s Y G₂) ∧ (Q π K L s Y G₁ → Q π K L s Y G₂ → Q π K L s Y G₃) ∧
      (Q π K L s Y G₂ → Q π K L s Y G₃ → Q π K L s Y G₁) := by
  obtain ⟨S⟩ := hS
  have hadd := chi_add π K L hL S h₁c h₁q h₂c h₂q h₃c h₃q
  refine ⟨fun hQ₁ hQ₃ J hJ => ?_, fun hQ₁ hQ₂ J hJ => ?_, fun hQ₂ hQ₃ J hJ => ?_⟩
  · obtain ⟨p₁, hp₁, h₁⟩ := hQ₁ J hJ
    obtain ⟨p₃, hp₃, h₃⟩ := hQ₃ J hJ
    refine ⟨p₁ + p₃, (degree_add_le _ _).trans_lt (max_lt hp₁ hp₃), fun n => ?_⟩
    rw [hadd n, eval_add, ← h₁ n, ← h₃ n]; push_cast; ring
  · obtain ⟨p₁, hp₁, h₁⟩ := hQ₁ J hJ
    obtain ⟨p₂, hp₂, h₂⟩ := hQ₂ J hJ
    refine ⟨p₂ - p₁, (degree_sub_le _ _).trans_lt (max_lt hp₂ hp₁), fun n => ?_⟩
    rw [eval_sub, ← h₁ n, ← h₂ n, hadd n]; push_cast; ring
  · obtain ⟨p₂, hp₂, h₂⟩ := hQ₂ J hJ
    obtain ⟨p₃, hp₃, h₃⟩ := hQ₃ J hJ
    refine ⟨p₂ - p₃, (degree_sub_le _ _).trans_lt (max_lt hp₂ hp₃), fun n => ?_⟩
    rw [eval_sub, ← h₂ n, ← h₃ n, hadd n]; push_cast; ring

noncomputable abbrev OZ (Z₀ : Closeds V) : OModulePresheaf π :=
  OModulePresheaf.pushforwardUnit π (Scheme.IdealSheafData.vanishingIdeal Z₀).subschemeι

include hL in

theorem hInt [IsProper π] (Z₀ : Closeds V) (hne : (Z₀ : Set V).Nonempty)
    (hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z₀).subscheme)
    (ih : ∀ Y' < Z₀, ∀ G : OModulePresheaf π, G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y' →
      Q π K L s Y' G) :
    Q π K L s Z₀ (OZ π Z₀) := by
  suffices H : ∀ (m : ℕ) (J : Finset (Fin r)), J.card ≤ m → (Z₀ : Set V) ∩ zl s J = ∅ → P π K L J (OZ π Z₀) from
    fun J hJ => H J.card J le_rfl hJ
  intro m
  induction m with
  | zero =>
    intro J hJm hJ
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJm)
    rw [hJ0, commonZeroLocus_empty, Set.inter_univ] at hJ
    exact absurd hJ hne.ne_empty
  | succ m ihm =>
    intro J hJm hJ
    by_cases hvan : ∃ i ∈ J, (Z₀ : Set V) ⊆ ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V)
    ·
      obtain ⟨i, hi, hsub⟩ := hvan
      have hJ' : (Z₀ : Set V) ∩ zl s (J.erase i) = ∅ := by
        rw [commonZeroLocus_eq_inter_erase s hi] at hJ
        rw [← hJ]
        ext x
        exact ⟨fun hx => ⟨hx.1, hsub hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
      have hcard : (J.erase i).card ≤ m := by
        rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨p, hp, hχ⟩ := ihm (J.erase i) hcard hJ'
      refine ⟨p, hp.trans_le ?_, hχ⟩
      exact_mod_cast Finset.card_erase_le
    · push Not at hvan
      have hJne : J.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        rw [commonZeroLocus_empty, Set.inter_univ] at hJ
        exact hne.ne_empty hJ
      obtain ⟨i, hi⟩ := hJne

      obtain ⟨Y₁, G₁, hY₁, hY₁s, h₁c, h₁q, h₁s, hΔ⟩ :=
        OModulePresheaf.exists_eulerChar_twist_pushforwardUnit_succ_sub_eq_of_not_subset_support_zeroSchemeIdeal
          π K L hL (s i) Z₀ hne hint (hvan i hi)
      have hJ' : (Y₁ : Set V) ∩ zl s (J.erase i) = ∅ := by
        rw [commonZeroLocus_eq_inter_erase s hi] at hJ
        refine Set.eq_empty_of_subset_empty fun x hx => ?_
        rw [← hJ]
        exact ⟨hY₁.le hx.1, hY₁s hx.1, hx.2⟩
      obtain ⟨p₁, hp₁, hχ₁⟩ := ih Y₁ hY₁ G₁ h₁c h₁q h₁s (J.erase i) hJ'
      have hcardJ : J.card = (J.erase i).card + 1 := by
        rw [Finset.card_erase_of_mem hi]
        have := Finset.card_pos.mpr ⟨i, hi⟩
        omega

      have hq : (p₁.comp (X + 1)).degree < ((J.erase i).card : ℕ) := by
        by_cases h1 : p₁ = 0
        · simp [h1]
        · have hn : p₁.natDegree < (J.erase i).card := (natDegree_lt_iff_degree_lt h1).mpr hp₁
          refine (degree_le_natDegree).trans_lt ?_
          have hc : (p₁.comp (X + 1)).natDegree ≤ p₁.natDegree := by
            refine natDegree_comp_le.trans ?_
            have : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
            rw [this, mul_one]
          exact_mod_cast lt_of_le_of_lt hc hn
      obtain ⟨p, hp, hχ⟩ := poly_of_delta (fun n => (chi π K L (OZ π Z₀) n : ℚ)) _ _ hq fun n => by
        have := hΔ n
        rw [eval_comp, eval_add, eval_X, eval_one]
        have h1 := hχ₁ (n + 1)
        push_cast at h1
        rw [← h1]
        show (chi π K L (OZ π Z₀) (n + 1) : ℚ) - chi π K L (OZ π Z₀) n = _
        exact_mod_cast this
      exact ⟨p, by rw [hcardJ]; exact hp, hχ⟩

include hL in

theorem Q_all [IsProper π] :
    ∀ (Y : Closeds V) (G : OModulePresheaf π), G.IsCoherent → G.IsQuasicoherent → G.SupportedIn Y →
      Q π K L s Y G :=
  OModulePresheaf.forall_coherent_of_forall_integral π (Q π K L s)
    (fun Y G hG => Q_zero π K L s Y G hG) (fun Y Y' G h hQ => Q_mono π K L s Y Y' G h hQ)
    (fun Y G₁ G₂ G₃ hS h₁c h₁q h₂c h₂q h₃c h₃q => Q_ext π K L hL s Y G₁ G₂ G₃ hS h₁c h₁q h₂c h₂q h₃c h₃q)
    (fun Z₀ hne hint ih => hInt π K L hL s Z₀ hne hint ih)

include hL in
private theorem _root_.SectionVanishing.card [IsProper π] (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ) (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r := by
  have hJ : (Y : Set V) ∩ zl s Finset.univ = ∅ := by rw [commonZeroLocus_univ]; exact hs
  obtain ⟨p', hp', hχ⟩ := Q_all π K L hL s Y G hc hq hY Finset.univ hJ
  have hpp' : p = p' := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℚ))) ?_
      (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨n, rfl⟩
    exact (hp n).symm.trans (hχ n)
  rw [hpp']
  simpa [Finset.card_univ, Fintype.card_fin] using hp'

p2m_export "SectionVanishing" "card"
end Inputs

end SectionVanishing

theorem solution
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))
    (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ)
    (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r :=
  SectionVanishing.card π K L hL s G hc hq Y hY hs p hp
end S_AlgebraicGeometry_OModulePresheaf_degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.OModulePresheaf.degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    {r : ℕ} (s : Fin r → (𝟙_ V.Modules ⟶ L))
    (G : OModulePresheaf π) (hc : G.IsCoherent) (hq : G.IsQuasicoherent)
    (Y : Closeds V) (hY : G.SupportedIn Y)
    (hs : (Y : Set V) ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅)
    (p : Polynomial ℚ)
    (hp : ∀ n : ℕ, ((G.twist (L.tensorPow n)).eulerChar K : ℚ) = p.eval (n : ℚ)) :
    p.degree < r := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty.solution
end
