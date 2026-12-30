import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidalBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FibreOverRationalPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafSections.FiniteOfProper
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.ResidueUpperSemicontinuity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.MonoidalLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModuleTensor.UnitEndomorphismMultiplication
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.SubfunctorRepresentability
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.AlgebraicallyTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.IsoOfLocallySurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafInternalHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.PullbackDualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.DualMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationPicZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffMumfordSliceTrivial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemIffTranslateIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_le_finrank_sections_residueField_fibre_iff_exists_unit_hom_pullback_sliceAt_ne_zero
attribute [-instance] AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation Opposite"

namespace FibreIdent

def HasSec {X : Scheme.{0}} (M : X.Modules) : Prop := ∃ s : 𝟙_ X.Modules ⟶ M, s ≠ 0

theorem hasSec_of_iso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') : HasSec M → HasSec M' := by
  rintro ⟨s, hs⟩
  refine ⟨s ≫ e.hom, fun h => hs ?_⟩
  rw [← cancel_mono e.hom, h, zero_comp]

theorem hasSec_iff_of_iso {X : Scheme.{0}} {M M' : X.Modules} (e : M ≅ M') : HasSec M ↔ HasSec M' :=
  ⟨hasSec_of_iso e, hasSec_of_iso e.symm⟩

theorem faithful_pullback_of_isIso {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] : (Scheme.Modules.pullback e).Faithful :=
  Functor.Faithful.of_comp_iso
    (Scheme.Modules.pullbackComp (inv e) e ≪≫ Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫
      Scheme.Modules.pullbackId Y)

theorem map_ne_zero_of_isIso {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] {M N : Y.Modules} {s : M ⟶ N} (hs : s ≠ 0) :
    (Scheme.Modules.pullback e).map s ≠ 0 := by
  haveI := faithful_pullback_of_isIso e
  intro h
  exact hs ((Functor.map_eq_zero_iff (Scheme.Modules.pullback e)).1 h)

theorem hasSec_pullback_iff {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (M : Y.Modules) :
    HasSec ((Scheme.Modules.pullback e).obj M) ↔ HasSec M := by
  constructor
  · rintro ⟨s, hs⟩

    let G := Scheme.Modules.pullback (inv e)
    let back : (Scheme.Modules.pullback e ⋙ G) ≅ 𝟭 _ :=
      Scheme.Modules.pullbackComp (inv e) e ≪≫ Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e) ≪≫
        Scheme.Modules.pullbackId Y
    refine ⟨(Scheme.Modules.pullbackTensorUnitObjIso (inv e)).inv ≫ G.map s ≫ (back.app M).hom, fun h => ?_⟩
    have h2 : G.map s ≫ (back.app M).hom = 0 :=
      (cancel_epi (Scheme.Modules.pullbackTensorUnitObjIso (inv e)).inv).1 (h.trans comp_zero.symm)
    have h1 : G.map s = 0 := (cancel_mono (back.app M).hom).1 (h2.trans zero_comp.symm)
    exact map_ne_zero_of_isIso (inv e) hs h1
  · rintro ⟨s, hs⟩
    refine ⟨(Scheme.Modules.pullbackTensorUnitObjIso e).inv ≫ (Scheme.Modules.pullback e).map s, fun h => ?_⟩
    have h1 : (Scheme.Modules.pullback e).map s = 0 := by
      rw [← cancel_epi (Scheme.Modules.pullbackTensorUnitObjIso e).inv, h, comp_zero]
    exact map_ne_zero_of_isIso e hs h1

def toU {X : Scheme.{0}} (V : X.Opens) (t : Γ(X, V)) : Γ(𝟙_ X.Modules, V) := t
theorem toU_mul {X : Scheme.{0}} (V : X.Opens) (a t : Γ(X, V)) : toU V (a * t) = a • toU V t := rfl

theorem unit_hom_app {X : Scheme.{0}} {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (V : X.Opens) (t : Γ(X, V)) :
    s.app V (toU V t) = t • M.presheaf.map (homOfLE (le_top (a := V))).op (s.app ⊤ (toU ⊤ 1)) := by
  have hnat := PresheafOfModules.naturality_apply s.val (homOfLE (le_top (a := V))).op (toU ⊤ 1)
  have h1 : (𝟙_ X.Modules).val.map (homOfLE (le_top (a := V))).op (toU ⊤ 1) = toU V 1 := by
    change X.presheaf.map (homOfLE (le_top (a := V))).op 1 = 1; exact map_one _
  rw [h1] at hnat
  have ht : toU V t = t • toU V 1 := by rw [← toU_mul, mul_one]
  rw [ht, Scheme.Modules.Hom.app_smul]
  congr 1

def secFamily {X : Scheme.{0}} (M : X.Modules) (n : Γ(M, ⊤)) : M.val.sections :=
  ⟨fun V => M.presheaf.map (homOfLE (le_top (a := V.unop))).op n, fun {V W} g => by
    change M.presheaf.map g (M.presheaf.map (homOfLE (le_top (a := V.unop))).op n) =
      M.presheaf.map (homOfLE (le_top (a := W.unop))).op n
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun φ => M.presheaf.map φ n) (Subsingleton.elim _ _)⟩

theorem hasSec_iff_exists_ne_zero {X : Scheme.{0}} (M : X.Modules) :
    HasSec M ↔ ∃ n : Γ(M, ⊤), n ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.app ⊤ (toU ⊤ 1), fun h0 => hs ?_⟩
    apply Scheme.Modules.hom_ext
    intro V
    ext t
    change s.app V (toU V t) = 0
    rw [unit_hom_app, h0, map_zero, smul_zero]
  · rintro ⟨n, hn⟩
    refine ⟨M.unitHomEquiv.symm (secFamily M n), fun h0 => hn ?_⟩
    have h1 := SheafOfModules.unitHomEquiv_apply_coe M (M.unitHomEquiv.symm (secFamily M n)) (op ⊤)
    rw [Equiv.apply_symm_apply, h0] at h1
    change M.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op n = _ at h1
    have h2 : M.presheaf.map (homOfLE (le_top (a := (⊤ : X.Opens)))).op n = n := by
      have : (homOfLE (le_top (a := (⊤ : X.Opens)))) = 𝟙 _ := Subsingleton.elim _ _
      rw [this, op_id, M.presheaf.map_id]; rfl
    rw [← h2, h1]
    rfl

theorem one_le_finrank_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] :
    1 ≤ Module.finrank K V ↔ ∃ v : V, v ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero]
  exact Module.finrank_pos_iff_exists_ne_zero

section Chart

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (U : A.Opens) (hU : IsAffineOpen U)

abbrev chartMap : pullback f (hU.fromSpec ≫ f) ⟶ Spec Γ(A, U) := pullback.snd f (hU.fromSpec ≫ f)

abbrev mMap : pullback f (hU.fromSpec ≫ f) ⟶ pullback f f :=
  pullback.lift (pullback.fst f (hU.fromSpec ≫ f)) (pullback.snd f (hU.fromSpec ≫ f) ≫ hU.fromSpec)
    (by rw [Category.assoc]; exact pullback.condition)

variable (R : Type) [CommRing R] [Algebra Γ(A, U) R]

abbrev fib : Scheme.{0} := pullback (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) R)

abbrev fibι : fib f U hU R ⟶ pullback f (hU.fromSpec ≫ f) :=
  pullback.fst (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) R)

abbrev fibπ : fib f U hU R ⟶ Spec (CommRingCat.of R) :=
  pullback.snd (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) R)

theorem exists_iso_fib {R' : Type} [CommRing R'] [Algebra Γ(A, U) R'] (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
    [IsIso g] (hg : Scheme.TwoAffineOpenCover.specMap Γ(A, U) R' = g ≫ Scheme.TwoAffineOpenCover.specMap Γ(A, U) R) :
    ∃ e : fib f U hU R' ⟶ fib f U hU R, IsIso e ∧ e ≫ fibι f U hU R = fibι f U hU R' := by
  let e : fib f U hU R' ⟶ fib f U hU R :=
    pullback.lift (fibι f U hU R') (fibπ f U hU R' ≫ g) (by rw [Category.assoc, ← hg]; exact pullback.condition)
  let e' : fib f U hU R ⟶ fib f U hU R' :=
    pullback.lift (fibι f U hU R) (fibπ f U hU R ≫ inv g)
      (by rw [Category.assoc, hg, IsIso.inv_hom_id_assoc]; exact pullback.condition)
  refine ⟨e, ⟨⟨e', ?_, ?_⟩⟩, pullback.lift_fst _ _ _⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id, Category.id_comp]

end Chart

theorem main
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ)
    (U : A.Opens) (hU : IsAffineOpen U)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (𝔭 : PrimeSpectrum Γ(A, U))
    (h𝔭 : hU.fromSpec.base 𝔭 = x.1.base (IsLocalRing.closedPoint k)) :
    (1 ≤ @Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback (fibι f U hU 𝔭.asIdeal.ResidueField)).obj ((Scheme.Modules.pullback (mMap f U hU)).obj Λ), ⊤)
        _ _ (Scheme.TwoAffineOpenCover.moduleSectionsOfHom (fibπ f U hU 𝔭.asIdeal.ResidueField)
          ((Scheme.Modules.pullback (fibι f U hU 𝔭.asIdeal.ResidueField)).obj ((Scheme.Modules.pullback (mMap f U hU)).obj Λ)) ⊤)) ↔
      HasSec ((Scheme.Modules.pullback (sliceAt f x)).obj Λ) := by
  classical
  haveI : IsProper f := hA.proper
  set κ := 𝔭.asIdeal.ResidueField with hκ

  let N : (fib f U hU κ).Modules :=
    (Scheme.Modules.pullback (fibι f U hU κ)).obj ((Scheme.Modules.pullback (mMap f U hU)).obj Λ)
  have hN : Scheme.Modules.IsInvertible N := (hΛ.pullback _).pullback _
  haveI : IsProper (fibπ f U hU κ) := inferInstance
  have hfin := AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper κ (fibπ f U hU κ) N hN

  have step1 : (1 ≤ @Module.finrank κ Γ(N, ⊤) _ _ (Scheme.TwoAffineOpenCover.moduleSectionsOfHom (fibπ f U hU κ) N ⊤)) ↔
      HasSec N := by
    rw [hasSec_iff_exists_ne_zero]
    exact @one_le_finrank_iff κ Γ(N, ⊤) _ _ (Scheme.TwoAffineOpenCover.moduleSectionsOfHom (fibπ f U hU κ) N ⊤) hfin
  refine step1.trans ?_

  letI alg : Algebra k Γ(A, U) := (Spec.preimage (hU.fromSpec ≫ f)).hom.toAlgebra
  have hi : hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(A, U))) := (Spec.map_preimage _).symm
  have hpt : ∀ p : PrimeSpectrum k, p = IsLocalRing.closedPoint k := fun p =>
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
  have hrange : Set.range x.1.base ⊆ Set.range hU.fromSpec.base := by
    rintro _ ⟨p, rfl⟩
    rw [hpt p, ← h𝔭]
    exact ⟨𝔭, rfl⟩
  let x' : Spec (CommRingCat.of k) ⟶ Spec Γ(A, U) := IsOpenImmersion.lift hU.fromSpec x.1 hrange
  have hx' : x' ≫ hU.fromSpec = x.1 := IsOpenImmersion.lift_fac _ _ _
  let χ₀ : Γ(A, U) ⟶ CommRingCat.of k := Spec.preimage x'
  have hχ₀ : Spec.map χ₀ = x' := Spec.map_preimage _
  have hcomp : Spec.preimage (hU.fromSpec ≫ f) ≫ χ₀ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hχ₀, Spec.map_preimage, ← Category.assoc, hx']
    exact x.2
  let χ : Γ(A, U) →ₐ[k] k :=
    { toRingHom := χ₀.hom
      commutes' := fun r => by
        change (Spec.preimage (hU.fromSpec ≫ f) ≫ χ₀).hom r = r
        rw [hcomp]
        rfl }
  have h𝔭' : 𝔭 = x'.base (IsLocalRing.closedPoint k) := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [h𝔭, ← hx']
    rfl
  have hχ : ∀ b : Γ(A, U), b ∈ 𝔭.asIdeal ↔ χ b = 0 := by
    intro b
    rw [h𝔭', ← hχ₀]
    change b ∈ Ideal.comap χ₀.hom (IsLocalRing.closedPoint k).asIdeal ↔ _
    rw [Ideal.mem_comap]
    change χ₀.hom b ∈ IsLocalRing.maximalIdeal k ↔ χ₀.hom b = 0
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  have hsurj : Function.Surjective χ₀.hom := fun r => ⟨algebraMap k Γ(A, U) r, χ.commutes r⟩
  haveI hmax : 𝔭.asIdeal.IsMaximal := by
    have : 𝔭.asIdeal = RingHom.ker χ₀.hom := Ideal.ext fun b => by rw [hχ b, RingHom.mem_ker]; rfl
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective χ₀.hom hsurj

  obtain ⟨Φ, hΦ, -, -, -, hmod⟩ :=
    AlgebraicGeometry.Scheme.exists_iso_pullback_snd_specMap_quotient_comp_fst_fst_eq_id f Γ(A, U) hU.fromSpec hi
      𝔭.asIdeal χ hχ
  obtain ⟨eΦ⟩ := hmod Λ

  let q : (Γ(A, U) ⧸ 𝔭.asIdeal) →+* κ := algebraMap _ _
  let qe : (Γ(A, U) ⧸ 𝔭.asIdeal) ≃+* κ := RingEquiv.ofBijective q (Ideal.bijective_algebraMap_quotient_residueField _)
  let g : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of (Γ(A, U) ⧸ 𝔭.asIdeal)) := Spec.map qe.toCommRingCatIso.hom
  haveI : IsIso g := inferInstance
  have hg : Scheme.TwoAffineOpenCover.specMap Γ(A, U) κ = g ≫ Scheme.TwoAffineOpenCover.specMap Γ(A, U) (Γ(A, U) ⧸ 𝔭.asIdeal) := by
    change Spec.map (CommRingCat.ofHom (algebraMap Γ(A, U) κ)) =
      Spec.map (CommRingCat.ofHom q) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(A, U) (Γ(A, U) ⧸ 𝔭.asIdeal)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, IsScalarTower.algebraMap_eq Γ(A, U) (Γ(A, U) ⧸ 𝔭.asIdeal) κ]
  obtain ⟨e, he, heι⟩ := exists_iso_fib f U hU (Γ(A, U) ⧸ 𝔭.asIdeal) g hg
  haveI := he

  have step2 : HasSec N ↔ HasSec ((Scheme.Modules.pullback (fibι f U hU (Γ(A, U) ⧸ 𝔭.asIdeal))).obj
      ((Scheme.Modules.pullback (mMap f U hU)).obj Λ)) := by
    refine (hasSec_iff_of_iso ?_).trans (hasSec_pullback_iff e _)
    exact (Scheme.Modules.pullbackCongr heι.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp e _).app _).symm
  refine step2.trans ?_

  refine (hasSec_pullback_iff Φ _).symm.trans ?_
  refine (hasSec_iff_of_iso eΦ).trans ?_

  have hχx : Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hU.fromSpec = x.1 := by
    change Spec.map χ₀ ≫ hU.fromSpec = x.1
    rw [hχ₀, hx']
  have hslice : sliceAt f x = pullback.fst f (𝟙 _) ≫
      pullback.lift (𝟙 A) (f ≫ Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hU.fromSpec)
        (by rw [Category.id_comp, Category.assoc, Category.assoc, hi, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
              show χ.toRingHom.comp (algebraMap k Γ(A, U)) = RingHom.id k from RingHom.ext fun x => χ.commutes x,
              CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) := by
    apply pullback.hom_ext
    · simp only [sliceAt, pullback.lift_fst, Category.assoc, Category.comp_id]
    · simp only [sliceAt, pullback.lift_snd, Category.assoc]
      rw [hχx, ← Category.assoc, pullback.condition, Category.comp_id]
  rw [hasSec_iff_of_iso ((Scheme.Modules.pullbackCongr hslice).app Λ ≪≫ ((Scheme.Modules.pullbackComp _ _).app Λ).symm)]
  exact (hasSec_pullback_iff _ _).symm

end FibreIdent

open FibreIdent in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ)
    (U : A.Opens) (hU : IsAffineOpen U)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (𝔭 : PrimeSpectrum Γ(A, U))
    (h𝔭 : hU.fromSpec.base 𝔭 = x.1.base (IsLocalRing.closedPoint k)) :
    let m : pullback f (hU.fromSpec ≫ f) ⟶ pullback f f :=
      Limits.pullback.lift (Limits.pullback.fst f (hU.fromSpec ≫ f)) (Limits.pullback.snd f (hU.fromSpec ≫ f) ≫ hU.fromSpec)
        (by rw [Category.assoc]; exact Limits.pullback.condition)
    let ι := Limits.pullback.fst (Limits.pullback.snd f (hU.fromSpec ≫ f))
      (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField)
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd (Limits.pullback.snd f (hU.fromSpec ≫ f))
        (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField))
      ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback m).obj Λ)) ⊤
    (1 ≤ Module.finrank 𝔭.asIdeal.ResidueField Γ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback m).obj Λ), ⊤)) ↔
      ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0 := by
  intro m ι
  exact main k f L hA Λ hΛ U hU x 𝔭 h𝔭
end
end S_AlgebraicGeometry_Polarisation_le_finrank_sections_residueField_fibre_iff_exists_unit_hom_pullback_sliceAt_ne_zero
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I
attribute [-instance] DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq
attribute [-simp] DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.le_finrank_sections_residueField_fibre_iff_exists_unit_hom_pullback_sliceAt_ne_zero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ)
    (U : A.Opens) (hU : IsAffineOpen U)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (𝔭 : PrimeSpectrum Γ(A, U))
    (h𝔭 : hU.fromSpec.base 𝔭 = x.1.base (IsLocalRing.closedPoint k)) :
    let m : pullback f (hU.fromSpec ≫ f) ⟶ pullback f f :=
      Limits.pullback.lift (Limits.pullback.fst f (hU.fromSpec ≫ f)) (Limits.pullback.snd f (hU.fromSpec ≫ f) ≫ hU.fromSpec)
        (by rw [Category.assoc]; exact Limits.pullback.condition)
    let ι := Limits.pullback.fst (Limits.pullback.snd f (hU.fromSpec ≫ f))
      (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField)
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
      (Limits.pullback.snd (Limits.pullback.snd f (hU.fromSpec ≫ f))
        (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField))
      ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback m).obj Λ)) ⊤
    (1 ≤ Module.finrank 𝔭.asIdeal.ResidueField Γ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback m).obj Λ), ⊤)) ↔
      ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_le_finrank_sections_residueField_fibre_iff_exists_unit_hom_pullback_sliceAt_ne_zero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul
attribute [-instance] ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation Topology"

namespace FibreH0Locus

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (hA : AbelianSchemePropertyBundle k f) (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ)
  (U : A.Opens) (hU : IsAffineOpen U)

abbrev chartBase : Spec Γ(A, U) ⟶ Spec (CommRingCat.of k) := hU.fromSpec ≫ f

abbrev chartTotal : Scheme.{0} := pullback f (chartBase f U hU)

abbrev chartMap : chartTotal f U hU ⟶ Spec Γ(A, U) := pullback.snd f (chartBase f U hU)

def chartToProd : chartTotal f U hU ⟶ pullback f f :=
  pullback.lift (pullback.fst f (chartBase f U hU)) (pullback.snd f (chartBase f U hU) ≫ hU.fromSpec)
    (by rw [Category.assoc]; exact pullback.condition)

abbrev chartMod : (chartTotal f U hU).Modules := (Scheme.Modules.pullback (chartToProd f U hU)).obj Λ

def chartLocus : Set (PrimeSpectrum Γ(A, U)) :=
  {𝔭 : PrimeSpectrum Γ(A, U) |
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField))).obj (chartMod f Λ U hU)) ⊤
      1 ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst (chartMap f U hU) (Scheme.TwoAffineOpenCover.specMap Γ(A, U) 𝔭.asIdeal.ResidueField))).obj (chartMod f Λ U hU), ⊤)}

include hA hΛ in
theorem isClosed_chartLocus : IsClosed (chartLocus f Λ U hU) := by
  haveI : IsProper f := hA.proper
  haveI : Smooth f := hA.smooth
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsNoetherianRing Γ(A, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsProper (chartMap f U hU) := inferInstance
  haveI : Flat (chartMap f U hU) := inferInstance
  exact AlgebraicGeometry.Scheme.Modules.isClosed_setOf_le_finrank_sections_pullback_residueField (chartMap f U hU)
    (chartMod f Λ U hU) ((hΛ.pullback _).1) 1

include hA hΛ in

theorem fibre_ident (L : RelativeGroupLaw k f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (𝔭 : PrimeSpectrum Γ(A, U))
    (h𝔭 : hU.fromSpec.base 𝔭 = x.1.base (IsLocalRing.closedPoint k)) :
    𝔭 ∈ chartLocus f Λ U hU ↔
      ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0 :=
  AlgebraicGeometry.Polarisation.le_finrank_sections_residueField_fibre_iff_exists_unit_hom_pullback_sliceAt_ne_zero k f L hA Λ hΛ U hU x 𝔭 h𝔭

theorem mem_image_of_mem_closure {S : Set (PrimeSpectrum Γ(A, U))} (hS : IsClosed S) {a : A}
    (haU : a ∈ (U : Set A)) (ha : a ∈ closure (hU.fromSpec.base '' S)) : a ∈ hU.fromSpec.base '' S := by
  classical
  by_contra hnot
  have hrange : a ∈ Set.range hU.fromSpec.base := by rw [IsAffineOpen.range_fromSpec]; exact haU
  obtain ⟨𝔮, rfl⟩ := hrange
  have hmem : hU.fromSpec.base 𝔮 ∈ hU.fromSpec.base '' Sᶜ := ⟨𝔮, fun h => hnot ⟨𝔮, h, rfl⟩, rfl⟩
  have hopen : IsOpen (hU.fromSpec.base '' Sᶜ) := hU.fromSpec.isOpenEmbedding.isOpenMap _ hS.isOpen_compl
  rw [mem_closure_iff] at ha
  obtain ⟨b, ⟨𝔮₁, h1, rfl⟩, ⟨𝔮₂, h2, h12⟩⟩ := ha _ hopen hmem
  have : 𝔮₂ = 𝔮₁ := hU.fromSpec.isOpenEmbedding.injective h12
  exact h1 (this ▸ h2)

end FibreH0Locus

open FibreH0Locus in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0 := by
  classical
  let pt := IsLocalRing.closedPoint k
  let P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → Prop := fun x =>
    ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0
  let G : Set A := {a | ∃ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, x.1.base pt = a ∧ P x}
  refine ⟨closure G, isClosed_closure, fun x => ⟨fun hx => ?_, fun hP => subset_closure ⟨x, rfl, hP⟩⟩⟩

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := A.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x.1.base pt)) isOpen_univ
  have hxU' : x.1.base pt ∈ Set.range hU.fromSpec.base := by rw [IsAffineOpen.range_fromSpec]; exact hxU
  obtain ⟨𝔭, h𝔭⟩ := hxU'
  rw [← fibre_ident f hA Λ hΛ U hU L x 𝔭 h𝔭]

  have hS := isClosed_chartLocus f hA Λ hΛ U hU
  have hGU : (U : Set A) ∩ G ⊆ hU.fromSpec.base '' chartLocus f Λ U hU := by
    rintro a ⟨haU, ⟨y, rfl, hy⟩⟩
    have hyU : y.1.base pt ∈ Set.range hU.fromSpec.base := by rw [IsAffineOpen.range_fromSpec]; exact haU
    obtain ⟨𝔮, h𝔮⟩ := hyU
    exact ⟨𝔮, (fibre_ident f hA Λ hΛ U hU L y 𝔮 h𝔮).2 hy, h𝔮⟩
  have h1 : x.1.base pt ∈ closure ((U : Set A) ∩ G) := U.2.inter_closure ⟨hxU, hx⟩
  have h2 : x.1.base pt ∈ closure (hU.fromSpec.base '' chartLocus f Λ U hU) := closure_mono hGU h1
  obtain ⟨𝔮, h𝔮S, h𝔮⟩ := mem_image_of_mem_closure U hU hS hxU h2
  have : 𝔮 = 𝔭 := hU.fromSpec.isOpenEmbedding.injective (h𝔮.trans h𝔭.symm)
  exact this ▸ h𝔮S
end
end S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator
attribute [-instance] PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        ∃ s : 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules ⟶ (Scheme.Modules.pullback (sliceAt f x)).obj Λ, s ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_zero_of_forall_app_eq_zero_of_isIntegral

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace LineBundleHomVanishing

variable {X : Scheme.{u}}

theorem res_injective [IsIntegral X] {V W : X.Opens} (i : W ≤ V) (hW : Nonempty W) :
    Function.Injective (X.presheaf.map (homOfLE i).op) := by
  obtain ⟨⟨x, hx⟩⟩ := hW
  intro a b h
  have ha := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE i) x hx a
  have hb := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE i) x hx b
  apply germ_injective_of_isIntegral X x (i hx)
  rw [← ha, ← hb, h]

theorem restrict_map_apply {N : X.Modules} (U : X.Opens) {W W' : (U : Scheme.{u}).Opens} (i : W' ≤ W)
    (n : Γ(N.restrict U.ι, W)) :
    (N.restrict U.ι).presheaf.map (homOfLE i).op n =
      N.presheaf.map (homOfLE (Scheme.Hom.image_mono U.ι i)).op (show Γ(N, U.ι ''ᵁ W) from n) := rfl

end LineBundleHomVanishing

open LineBundleHomVanishing in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (hN : Scheme.Modules.IsInvertible N) (f : M ⟶ N)
    (U : X.Opens) (hU : Nonempty U) (h : ∀ V : X.Opens, V ≤ U → f.app V = 0) : f = 0 := by
  apply Scheme.Modules.hom_ext
  intro W
  ext m
  change f.app W m = 0
  set n : Γ(N, W) := f.app W m with hn

  have key : ∀ y ∈ W, ∃ V : X.Opens, V ≤ W ∧ y ∈ V ∧
      ∀ (hV : V ≤ W), N.presheaf.map (homOfLE hV).op n = 0 := by
    intro y hyW
    obtain ⟨Uy, hyU, ⟨eU⟩⟩ := hN.exists_trivialization y
    let e : N.restrict Uy.ι ≅ SheafOfModules.unit (Uy : Scheme.{u}).ringCatSheaf :=
      (Scheme.Modules.restrictFunctorIsoPullback Uy.ι).app N ≪≫ eU
    let W' : (Uy : Scheme.{u}).Opens := Uy.ι ⁻¹ᵁ W
    let W'' : (Uy : Scheme.{u}).Opens := Uy.ι ⁻¹ᵁ (W ⊓ U)
    have hW''W' : W'' ≤ W' := fun z hz => hz.1
    have himW' : Uy.ι ''ᵁ W' ≤ W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact inf_le_right
    have himW'' : Uy.ι ''ᵁ W'' ≤ U := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact fun z hz => hz.2.2
    have hyim : y ∈ Uy.ι ''ᵁ W' := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]; exact ⟨hyU, hyW⟩

    have hne : Nonempty (Uy.ι ''ᵁ W'') := by
      have h1 : ((Uy ⊓ W : X.Opens) : Set X).Nonempty := ⟨y, hyU, hyW⟩
      obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (Uy ⊓ W).isOpen U.isOpen h1
        (hU.elim fun u => ⟨u.1, u.2⟩)
      refine ⟨⟨z, ?_⟩⟩
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact ⟨hz.1.1, hz.1.2, hz.2⟩
    refine ⟨Uy.ι ''ᵁ W', himW', hyim, fun hV => ?_⟩

    set n' : Γ(N.restrict Uy.ι, W') := N.presheaf.map (homOfLE hV).op n with hn'

    have hn'' : (N.restrict Uy.ι).presheaf.map (homOfLE hW''W').op n' = 0 := by
      rw [restrict_map_apply, hn', hn]
      change (N.presheaf.map (homOfLE hV).op ≫ N.presheaf.map _) (f.app W m) = 0
      rw [← N.presheaf.map_comp, ← op_comp]
      have nat := ConcreteCategory.congr_hom
        (f.mapPresheaf.naturality (homOfLE (Scheme.Hom.image_mono Uy.ι hW''W') ≫ homOfLE hV).op) m
      simp only [Scheme.Modules.mapPresheaf_app] at nat
      change (f.app W ≫ N.presheaf.map _) m = 0
      rw [← nat]
      change f.app (Uy.ι ''ᵁ W'') (M.presheaf.map _ m) = 0
      rw [h _ himW'']
      rfl

    set g := e.hom.app W' n' with hg
    have hgres : (Scheme.Modules.presheaf (SheafOfModules.unit (Uy : Scheme.{u}).ringCatSheaf)).map
        (homOfLE hW''W').op g = 0 := by
      have nat := ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE hW''W').op) n'
      simp only [Scheme.Modules.mapPresheaf_app] at nat
      rw [hg]
      change ((e.hom.app W') ≫ (Scheme.Modules.presheaf (SheafOfModules.unit (Uy : Scheme.{u}).ringCatSheaf)).map (homOfLE hW''W').op) n' = 0
      rw [← nat]
      change e.hom.app W'' ((N.restrict Uy.ι).presheaf.map (homOfLE hW''W').op n') = 0
      rw [hn'', map_zero]
    have hg0 : g = 0 := by
      haveI := hne
      apply res_injective (X := X) (Scheme.Hom.image_mono Uy.ι hW''W') hne
      change X.presheaf.map (homOfLE (Scheme.Hom.image_mono Uy.ι hW''W')).op g =
        X.presheaf.map (homOfLE (Scheme.Hom.image_mono Uy.ι hW''W')).op (0 : Γ(X, Uy.ι ''ᵁ W'))
      rw [map_zero]
      exact hgres
    have hn'0 : n' = 0 := by
      have : n' = e.inv.app W' (e.hom.app W' n') := by
        change n' = (e.hom ≫ e.inv).app W' n'
        rw [Iso.hom_inv_id]
        rfl
      rw [this, ← hg, hg0, map_zero]
    exact hn'0

  choose V hVW hyV hzero using key
  let ι := {y : X // y ∈ W}
  let Vc : ι → X.Opens := fun y => V y.1 y.2
  have hcov : W ≤ iSup Vc := fun y hy => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyV y hy⟩
  exact TopCat.Sheaf.eq_of_locally_eq' (C := Ab) ⟨N.presheaf, N.isSheaf⟩ Vc W
    (fun y => homOfLE (hVW y.1 y.2)) hcov n 0
    (fun y => by rw [map_zero]; exact hzero y.1 y.2 (hVW y.1 y.2))
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_zero_of_forall_app_eq_zero_of_isIntegral
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_zero_of_forall_app_eq_zero_of_isIntegral
    {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (hN : Scheme.Modules.IsInvertible N) (f : M ⟶ N)
    (U : X.Opens) (hU : Nonempty U) (h : ∀ V : X.Opens, V ≤ U → f.app V = 0) : f = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_eq_zero_of_forall_app_eq_zero_of_isIntegral.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comp_ne_zero_of_ne_zero_of_isIntegral

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace LineBundlePairingNonzero

variable {X : Scheme.{u}}

theorem unitEnd_eq_zero_of (c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (h : (show Γ(X, ⊤) from c.app ⊤ (1 : Γ(X, ⊤))) = 0) : c = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  change (show Γ(X, U) from c.app U m) = (show Γ(X, U) from (0 : Γ(𝟙_ X.Modules, U) ⟶ Γ(𝟙_ X.Modules, U)) m)
  rw [AlgebraicGeometry.Scheme.Modules.unitHom_app_eq_mul c U m, h, map_zero, zero_mul]
  rfl

theorem unitEnd_comp_app (a b : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) :
    (show Γ(X, ⊤) from (a ≫ b).app ⊤ (1 : Γ(X, ⊤))) =
      (show Γ(X, ⊤) from b.app ⊤ (1 : Γ(X, ⊤))) * (show Γ(X, ⊤) from a.app ⊤ (1 : Γ(X, ⊤))) := by
  have h := AlgebraicGeometry.Scheme.Modules.unitHom_app_eq_mul b ⊤ (a.app ⊤ (1 : Γ(X, ⊤)))
  have hid : homOfLE (le_top (a := (⊤ : X.Opens))) = 𝟙 _ := rfl
  rw [hid, op_id, CategoryTheory.Functor.map_id] at h
  exact h

theorem restrict_map_zero (U : X.Opens) (M N : X.Modules) :
    (Scheme.Modules.restrictFunctor U.ι).map (0 : M ⟶ N) = 0 := by
  apply Scheme.Modules.hom_ext
  intro W
  rfl

theorem eq_image_preimage (U V : X.Opens) (hV : V ≤ U) : V = U.ι ''ᵁ (U.ι ⁻¹ᵁ V) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hV]

theorem eq_zero_of_restrict_eq_zero [IsIntegral X] {M N : X.Modules} (hN : Scheme.Modules.IsInvertible N)
    (f : M ⟶ N) (U : X.Opens) (hU : Nonempty U)
    (h : (Scheme.Modules.restrictFunctor U.ι).map f = 0) : f = 0 := by
  refine AlgebraicGeometry.Scheme.Modules.IsInvertible.eq_zero_of_forall_app_eq_zero_of_isIntegral hN f U hU ?_
  intro V hV
  rw [eq_image_preimage U V hV]
  change ((Scheme.Modules.restrictFunctor U.ι).map f).app (U.ι ⁻¹ᵁ V) = 0
  rw [h]
  rfl

end LineBundlePairingNonzero

open LineBundlePairingNonzero in
theorem solution
    {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (t : M ⟶ 𝟙_ X.Modules) (hs : s ≠ 0) (ht : t ≠ 0) : s ≫ t ≠ 0 := by
  intro hst

  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hxU, ⟨eU⟩⟩ := hM.exists_trivialization x
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  haveI : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  let R := Scheme.Modules.restrictFunctor U.ι
  let e : R.obj M ≅ 𝟙_ (U : Scheme.{u}).Modules := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ eU
  let rU : R.obj (𝟙_ X.Modules) ≅ 𝟙_ (U : Scheme.{u}).Modules :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (𝟙_ X.Modules) ≪≫ Scheme.Modules.pullbackUnitIso U.ι
  let α : 𝟙_ (U : Scheme.{u}).Modules ⟶ 𝟙_ (U : Scheme.{u}).Modules := rU.inv ≫ R.map s ≫ e.hom
  let β : 𝟙_ (U : Scheme.{u}).Modules ⟶ 𝟙_ (U : Scheme.{u}).Modules := e.inv ≫ R.map t ≫ rU.hom
  have hαβ : α ≫ β = 0 := by
    have : R.map s ≫ R.map t = 0 := by rw [← Functor.map_comp, hst]; exact restrict_map_zero U _ _
    simp only [α, β, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (R.map s), this, Limits.zero_comp, Limits.comp_zero]

  have hprod : (show Γ((U : Scheme.{u}), ⊤) from β.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤))) *
      (show Γ((U : Scheme.{u}), ⊤) from α.app ⊤ (1 : Γ((U : Scheme.{u}), ⊤))) = 0 := by
    rw [← unitEnd_comp_app, hαβ]
    rfl
  rcases mul_eq_zero.mp hprod with hb | ha
  ·
    have hβ : β = 0 := unitEnd_eq_zero_of β hb
    have htU : R.map t = 0 := by
      have : R.map t = e.hom ≫ β ≫ rU.inv := by simp [β]
      rw [this, hβ, Limits.zero_comp, Limits.comp_zero]
    exact ht (eq_zero_of_restrict_eq_zero (Scheme.Modules.isInvertible_unit X) t U inferInstance htU)
  ·
    have hα : α = 0 := unitEnd_eq_zero_of α ha
    have hsU : R.map s = 0 := by
      have : R.map s = rU.hom ≫ α ≫ e.inv := by simp [α]
      rw [this, hα, Limits.zero_comp, Limits.comp_zero]
    exact hs (eq_zero_of_restrict_eq_zero hM s U inferInstance hsU)
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comp_ne_zero_of_ne_zero_of_isIntegral
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.comp_ne_zero_of_ne_zero_of_isIntegral
    {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ X.Modules ⟶ M) (t : M ⟶ 𝟙_ X.Modules) (hs : s ≠ 0) (ht : t ≠ 0) : s ≫ t ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comp_ne_zero_of_ne_zero_of_isIntegral.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_unit_of_ne_zero_section_dual
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace TrivialityBySectionPair

universe u

theorem unitEnd_eq_zero_of {X : Scheme.{u}} (c : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (h : (show Γ(X, ⊤) from c.app ⊤ (1 : Γ(X, ⊤))) = 0) : c = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  change (show Γ(X, U) from c.app U m) = (show Γ(X, U) from (0 : Γ(𝟙_ X.Modules, U) ⟶ Γ(𝟙_ X.Modules, U)) m)
  rw [AlgebraicGeometry.Scheme.Modules.unitHom_app_eq_mul c U m, h, map_zero, zero_mul]
  rfl

noncomputable def coSectionMap {X : Scheme.{u}} {M : X.Modules} (s' : 𝟙_ X.Modules ⟶ Scheme.Modules.dual M) :
    M ⟶ 𝟙_ X.Modules :=
  (ρ_ M).inv ≫ MonoidalClosed.uncurry s'

theorem coSectionMap_ne_zero {X : Scheme.{u}} {M : X.Modules} (s' : 𝟙_ X.Modules ⟶ Scheme.Modules.dual M)
    (hs' : s' ≠ 0) : coSectionMap s' ≠ 0 := by
  intro h
  apply hs'
  have h1 : MonoidalClosed.uncurry s' = 0 := by
    have : (ρ_ M).hom ≫ coSectionMap s' = MonoidalClosed.uncurry s' := by
      simp [coSectionMap]
    rw [← this, h, Limits.comp_zero]
  haveI : (ihom M).IsRightAdjoint := ⟨_, ⟨ihom.adjunction M⟩⟩
  rw [← MonoidalClosed.curry_uncurry s', h1, MonoidalClosed.curry_eq]
  exact (congrArg (fun g => (ihom.coev M).app (𝟙_ X.Modules) ≫ g)
    (Functor.map_zero (ihom M) _ _)).trans Limits.comp_zero

end TrivialityBySectionPair

open TrivialityBySectionPair in
theorem solution
    {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ A.Modules ⟶ M) (s' : 𝟙_ A.Modules ⟶ Scheme.Modules.dual M) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    Nonempty (M ≅ 𝟙_ A.Modules) := by
  classical

  haveI := hA.smooth
  have hconn : ConnectedSpace A := by
    have h := hA.connectedFibres (IsLocalRing.closedPoint k)
    have huniv : f.base ⁻¹' {IsLocalRing.closedPoint k} = Set.univ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    have h' : _root_.IsConnected (Set.univ : Set A) := by
      convert h using 1
      exact huniv.symm
    exact connectedSpace_iff_univ.mpr h'
  haveI : PreconnectedSpace A := inferInstance
  haveI : Nonempty A := inferInstance
  haveI : IsIntegral A := AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace f

  have hΓ : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom := by
    refine GoodReductionJacobian.AbelianSchemePropertyBundle.bijective_appTop_fibre_of_isPullback hA (RingHom.id k) f
      (𝟙 A) ?_
    have : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _ := by
      rw [show CommRingCat.ofHom (RingHom.id k) = 𝟙 _ from rfl, Spec.map_id]
    rw [this]
    exact IsPullback.of_id_fst

  set t : M ⟶ 𝟙_ A.Modules := coSectionMap s' with ht_def
  have ht : t ≠ 0 := coSectionMap_ne_zero s' hs'
  have hc : s ≫ t ≠ 0 := AlgebraicGeometry.Scheme.Modules.IsInvertible.comp_ne_zero_of_ne_zero_of_isIntegral hM s t hs ht
  set c₀ : Γ(A, ⊤) := (show Γ(A, ⊤) from (s ≫ t).app ⊤ (1 : Γ(A, ⊤))) with hc₀_def
  have hc₀ : c₀ ≠ 0 := fun h0 => hc (unitEnd_eq_zero_of _ h0)

  have hunit : IsUnit c₀ := by
    obtain ⟨z, hz⟩ := hΓ.2 c₀
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hc₀
      rw [← hz, map_zero]
    rw [← hz]
    exact (IsUnit.mk0 z hz0).map _
  obtain ⟨u, hu⟩ := hunit.exists_left_inv

  have hsurj : ∀ (U : A.Opens) (r : Γ(𝟙_ A.Modules, U)), ∀ x ∈ U, ∃ (V : A.Opens) (i : V ≤ U),
      x ∈ V ∧ (𝟙_ A.Modules).presheaf.map (homOfLE i).op r ∈ Set.range (t.app V) := by
    intro U r x hx
    refine ⟨U, le_rfl, hx, ?_⟩
    refine ⟨s.app U (show Γ(𝟙_ A.Modules, U) from
      (A.presheaf.map (homOfLE (le_top (a := U))).op u * (show Γ(A, U) from r))), ?_⟩
    have hid : (𝟙_ A.Modules).presheaf.map (homOfLE (le_rfl : U ≤ U)).op r = r := by
      have : homOfLE (le_rfl : U ≤ U) = 𝟙 U := rfl
      rw [this, op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [hid]
    change (show Γ(A, U) from (s ≫ t).app U _) = (show Γ(A, U) from r)
    rw [AlgebraicGeometry.Scheme.Modules.unitHom_app_eq_mul, ← mul_assoc, ← map_mul]
    change A.presheaf.map (homOfLE le_top).op (c₀ * u) * (show Γ(A, U) from r) = _
    rw [mul_comm c₀ u, hu, map_one, one_mul]
  haveI : IsIso t :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.isIso_of_locallySurjective hM (Scheme.Modules.isInvertible_unit A) t hsurj
  exact ⟨asIso t⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_unit_of_ne_zero_section_dual
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.nonempty_iso_unit_of_ne_zero_section_dual
    {k : Type} [Field k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ A.Modules ⟶ M) (s' : 𝟙_ A.Modules ⟶ Scheme.Modules.dual M) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    Nonempty (M ≅ 𝟙_ A.Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_nonempty_iso_unit_of_ne_zero_section_dual.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_ne_zero_section_dual_slice
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace FibreCritSlice

theorem comp_iso_hom_ne_zero {C : Type*} [Category C] [HasZeroMorphisms C] {P Q R : C} {t : P ⟶ Q} (ht : t ≠ 0) (e : Q ≅ R) :
    t ≫ e.hom ≠ 0 := fun h => ht (by rw [← Category.comp_id t, ← e.hom_inv_id, ← Category.assoc, h, zero_comp])

theorem iso_hom_comp_ne_zero {C : Type*} [Category C] [HasZeroMorphisms C] {P Q R : C} {t : Q ⟶ R} (ht : t ≠ 0) (e : P ≅ Q) :
    e.hom ≫ t ≠ 0 := fun h => ht (by rw [← Category.id_comp t, ← e.inv_hom_id, Category.assoc, h, comp_zero])

theorem faithful_pullback_of_isIso {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] : (Scheme.Modules.pullback e).Faithful := by
  have i : Scheme.Modules.pullback e ⋙ Scheme.Modules.pullback (inv e) ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp (inv e) e ≪≫ Scheme.Modules.pullbackCongr (by simp) ≪≫ Scheme.Modules.pullbackId Y
  exact Functor.Faithful.of_comp_iso i

end FibreCritSlice

open FibreCritSlice in
theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (M : (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ _ ⟶ M) (s' : 𝟙_ _ ⟶ Scheme.Modules.dual M) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    Nonempty (M ≅ 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) := by
  classical
  let P : Scheme.{0} := pullback f (𝟙 (Spec (CommRingCat.of k)))
  let π : P ⟶ A := pullback.fst f (𝟙 (Spec (CommRingCat.of k)))
  haveI : IsIso π := inferInstance
  let ρ : A ⟶ P := inv π
  let G := Scheme.Modules.pullback ρ
  haveI : G.Faithful := faithful_pullback_of_isIso ρ
  let M' : A.Modules := G.obj M
  have hM' : Scheme.Modules.IsInvertible M' := hM.pullback ρ

  let uA : G.obj (𝟙_ P.Modules) ≅ 𝟙_ A.Modules := Scheme.Modules.pullbackTensorUnitObjIso ρ
  have hGs : G.map s ≠ 0 := fun h => hs ((G.map_eq_zero_iff).1 h)
  let s₁ : 𝟙_ A.Modules ⟶ M' := uA.inv ≫ G.map s
  have hs₁ : s₁ ≠ 0 := iso_hom_comp_ne_zero hGs uA.symm

  obtain ⟨eD⟩ := hM.pullback_dual_monoidalV2 ρ
  have hGs' : G.map s' ≠ 0 := fun h => hs' ((G.map_eq_zero_iff).1 h)
  let s₁' : 𝟙_ A.Modules ⟶ Scheme.Modules.dual M' := uA.inv ≫ G.map s' ≫ eD.hom
  have hs₁' : s₁' ≠ 0 := by
    have h1 : G.map s' ≫ eD.hom ≠ 0 := comp_iso_hom_ne_zero hGs' eD
    exact iso_hom_comp_ne_zero h1 uA.symm
  obtain ⟨e'⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.nonempty_iso_unit_of_ne_zero_section_dual L hA M' hM' s₁ s₁' hs₁ hs₁'

  have hπρ : π ≫ ρ = 𝟙 P := IsIso.hom_inv_id π
  refine ⟨?_⟩
  calc M ≅ (Scheme.Modules.pullback (𝟙 P)).obj M := ((Scheme.Modules.pullbackId P).app M).symm
    _ ≅ (Scheme.Modules.pullback (π ≫ ρ)).obj M := ((Scheme.Modules.pullbackCongr hπρ).app M).symm
    _ ≅ (Scheme.Modules.pullback π).obj (G.obj M) := ((Scheme.Modules.pullbackComp π ρ).app M).symm
    _ ≅ (Scheme.Modules.pullback π).obj (𝟙_ A.Modules) := (Scheme.Modules.pullback π).mapIso e'
    _ ≅ 𝟙_ P.Modules := Scheme.Modules.pullbackTensorUnitObjIso π
end
end S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_ne_zero_section_dual_slice
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.nonempty_iso_unit_of_ne_zero_section_dual_slice
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (M : (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ _ ⟶ M) (s' : 𝟙_ _ ⟶ Scheme.Modules.dual M) (hs : s ≠ 0) (hs' : s' ≠ 0) :
    Nonempty (M ≅ 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_iso_unit_of_ne_zero_section_dual_slice.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_nonempty_pullback_sliceAt_iso_unit
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace SliceLocus

theorem id_tensorUnit_ne_zero (X : Scheme.{0}) [Nonempty X] : (𝟙 (𝟙_ X.Modules) : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ : (𝟙_ X.Modules ⟶ 𝟙_ X.Modules) => φ.app ⊤ (show Γ(𝟙_ X.Modules, ⊤) from (1 : Γ(X, ⊤)))) h
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h1
  haveI : Nonempty ↥(⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  exact one_ne_zero (α := Γ(X, ⊤)) h1

theorem exists_ne_zero_of_iso_unit {X : Scheme.{0}} [Nonempty X] {M : X.Modules} (e : M ≅ 𝟙_ X.Modules) :
    ∃ s : 𝟙_ X.Modules ⟶ M, s ≠ 0 := by
  refine ⟨e.inv, fun h => id_tensorUnit_ne_zero X ?_⟩
  rw [← e.inv_hom_id, h, zero_comp]

theorem comp_iso_ne_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {P Q R : C} {t : P ⟶ Q} (ht : t ≠ 0) (e : Q ≅ R) :
    t ≫ e.hom ≠ 0 := fun h => ht (by rw [← Category.comp_id t, ← e.hom_inv_id, ← Category.assoc, h, zero_comp])

end SliceLocus

open SliceLocus in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj Λ ≅ 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) := by
  classical

  haveI : Nonempty (pullback f (𝟙 (Spec (CommRingCat.of k))) : Scheme.{0}) := by
    obtain ⟨a, -⟩ := (hA.connectedFibres (IsLocalRing.closedPoint k)).nonempty
    haveI : IsIso (pullback.fst f (𝟙 (Spec (CommRingCat.of k)))) := inferInstance
    exact ⟨(inv (pullback.fst f (𝟙 (Spec (CommRingCat.of k))))).base a⟩
  let D := Scheme.Modules.dual Λ
  have hD : Scheme.Modules.IsInvertible D := hΛ.dual_monoidalV2.1
  obtain ⟨Z₁, hZ₁, h1⟩ := AlgebraicGeometry.Polarisation.exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero k f L hA Λ hΛ
  obtain ⟨Z₂, hZ₂, h2⟩ := AlgebraicGeometry.Polarisation.exists_isClosed_mem_iff_exists_unit_hom_pullback_sliceAt_ne_zero k f L hA D hD
  refine ⟨Z₁ ∩ Z₂, hZ₁.inter hZ₂, fun x => ?_⟩
  let σx := Scheme.Modules.pullback (sliceAt f x)
  have hMx : Scheme.Modules.IsInvertible (σx.obj Λ) := hΛ.pullback _
  obtain ⟨eDx⟩ := hΛ.pullback_dual_monoidalV2 (sliceAt f x)
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨s, hs⟩ := (h1 x).1 hx1
    obtain ⟨t, ht⟩ := (h2 x).1 hx2
    exact AlgebraicGeometry.Polarisation.nonempty_iso_unit_of_ne_zero_section_dual_slice k f L hA (σx.obj Λ) hMx s (t ≫ eDx.hom) hs (comp_iso_ne_zero ht eDx)
  · rintro ⟨e⟩

    obtain ⟨hdual, ⟨edual⟩⟩ := hMx.dual_monoidalV2
    have eD' : σx.obj D ≅ 𝟙_ _ :=
      calc σx.obj D ≅ Scheme.Modules.dual (σx.obj Λ) := eDx
        _ ≅ Scheme.Modules.dual (σx.obj Λ) ⊗ 𝟙_ _ := (ρ_ _).symm
        _ ≅ Scheme.Modules.dual (σx.obj Λ) ⊗ σx.obj Λ := whiskerLeftIso _ e.symm
        _ ≅ σx.obj Λ ⊗ Scheme.Modules.dual (σx.obj Λ) := β_ _ _
        _ ≅ 𝟙_ _ := edual
    exact ⟨(h1 x).2 (exists_ne_zero_of_iso_unit e), (h2 x).2 (exists_ne_zero_of_iso_unit eD')⟩
end
end S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_nonempty_pullback_sliceAt_iso_unit
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isClosed_mem_iff_nonempty_pullback_sliceAt_iso_unit
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (Λ : (pullback f f).Modules) (hΛ : Scheme.Modules.IsInvertible Λ) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        Nonempty ((Scheme.Modules.pullback (sliceAt f x)).obj Λ ≅ 𝟙_ (pullback f (𝟙 (Spec (CommRingCat.of k)))).Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isClosed_mem_iff_nonempty_pullback_sliceAt_iso_unit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_isClosed_mem_iff_nonempty_pullback_translation_iso
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free
attribute [-instance] CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ Q : L.AlgPoints hc k,
      (RelativeGroupLaw.AlgPoints.toPoint Q).1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛) := by
  classical

  have hD := h𝓛.dual_monoidalV2.1
  have hΛ : Scheme.Modules.IsInvertible (mumfordBundle f L 𝓛) :=
    (h𝓛.pullback _).tensor_monoidalV2 ((hD.pullback _).tensor_monoidalV2 (hD.pullback _))
  obtain ⟨Z, hZ, hZiff⟩ := AlgebraicGeometry.Polarisation.exists_isClosed_mem_iff_nonempty_pullback_sliceAt_iso_unit k f L hA (mumfordBundle f L 𝓛) hΛ
  refine ⟨Z, hZ, fun Q => ?_⟩
  let x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := toUnitPt f (RelativeGroupLaw.AlgPoints.toPoint Q)
  have e1 := hZiff x
  have e2 := AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_sliceAt_mumfordBundle_iso_unit k f L 𝓛 h𝓛 x
  have e3 := AlgebraicGeometry.Polarisation.mem_kernelPts_iff_nonempty_pullback_translate_iso k f L 𝓛 x
  exact e1.trans (e2.symm.trans e3)
end
end S_AlgebraicGeometry_RiemannForm_exists_isClosed_mem_iff_nonempty_pullback_translation_iso
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal
attribute [-instance] AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.PolarisedAbelianScheme.mk.injEq AlgebraicGeometry.PolarisedAbelianScheme.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension
attribute [-simp] NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.exists_isClosed_mem_iff_nonempty_pullback_translation_iso
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) :
    ∃ Z : Set A, IsClosed Z ∧ ∀ Q : L.AlgPoints hc k,
      (RelativeGroupLaw.AlgPoints.toPoint Q).1.base (IsLocalRing.closedPoint k) ∈ Z ↔
        Nonempty ((Scheme.Modules.pullback (translation f L (RelativeGroupLaw.AlgPoints.toPoint Q))).obj 𝓛 ≅ 𝓛) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_exists_isClosed_mem_iff_nonempty_pullback_translation_iso.solution
end
