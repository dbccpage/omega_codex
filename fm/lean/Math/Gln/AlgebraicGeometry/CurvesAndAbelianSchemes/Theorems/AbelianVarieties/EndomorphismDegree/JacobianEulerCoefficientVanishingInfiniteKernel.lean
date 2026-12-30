import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.TensorPowerBasic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.TwistingSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.BasicOpenLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PreimageBasicOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.TensorProduct
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.VanishingIffSupport
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.GeneratorPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.CoefficientIdeal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.Monoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Tensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Topology.KrullDimension.ProperClosedSubset
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TwistDegreeBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TwistPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomial
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SheavesOfModules.QuasicoherentTensorSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.BijectiveHomEquiv
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialCoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.LocallyTrivialQuasicoherent
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_of_surjective
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

universe u

namespace IsogenySurjectiveEndFiniteKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

section Alg

p2m_open "Polynomial AlgebraicGeometry.Polynomial"

theorem isIntegral_quotient_of_generators {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
    (s : Finset C) (hs : Algebra.adjoin R (s : Set C) = ⊤) (r : R)
    (hint : ∀ z ∈ s, IsIntegral R (r • z)) (m : Ideal R) [m.IsMaximal] (hrm : r ∉ m) :
    Algebra.IsIntegral (R ⧸ m) (C ⧸ m.map (algebraMap R C)) := by
  classical
  letI := Ideal.Quotient.field m
  set I : Ideal C := m.map (algebraMap R C) with hI
  let π : C →ₐ[R] C ⧸ I := Ideal.Quotient.mkₐ R I
  have hu : (Ideal.Quotient.mk m r) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hgen : ∀ z ∈ s, IsIntegral (R ⧸ m) (π z) := by
    intro z hz
    have h1 : IsIntegral R (π (r • z)) := (hint z hz).map π
    have h2 : IsIntegral (R ⧸ m) (π (r • z)) := h1.tower_top
    have h3 : π (r • z) = (Ideal.Quotient.mk m r) • π z := by
      rw [map_smul]
      exact (IsScalarTower.algebraMap_smul (R ⧸ m) r (π z)).symm
    rw [h3] at h2
    have h4 := h2.smul ((Ideal.Quotient.mk m r)⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at h4
  refine ⟨fun x => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  change IsIntegral (R ⧸ m) (π c)
  have hc : c ∈ Algebra.adjoin R (s : Set C) := by rw [hs]; exact Algebra.mem_top
  induction hc using Algebra.adjoin_induction with
  | mem z hz => exact hgen z hz
  | algebraMap a =>
      rw [AlgHom.commutes]
      rw [IsScalarTower.algebraMap_apply R (R ⧸ m) (C ⧸ I)]
      exact isIntegral_algebraMap
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem exists_ne_zero_forall_finite_liesOver (R C : Type*) [CommRing R] [IsDomain R] [CommRing C]
    [Algebra R C] [Algebra.FiniteType R C] [Algebra.IsAlgebraic R C] :
    ∃ r : R, r ≠ 0 ∧ ∀ (m : Ideal R), m.IsMaximal → r ∉ m →
      {Q : PrimeSpectrum C | Q.asIdeal.comap (algebraMap R C) = m}.Finite := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := C)
  obtain ⟨r, hr0, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples R s
  refine ⟨r, hr0, fun m hm hrm => ?_⟩
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  set I : Ideal C := m.map (algebraMap R C) with hI
  haveI hintC' : Algebra.IsIntegral (R ⧸ m) (C ⧸ I) :=
    isIntegral_quotient_of_generators s hs r hint m hrm
  haveI : Algebra.FiniteType R (C ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)
  haveI : Algebra.FiniteType (R ⧸ m) (C ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ m) (C ⧸ I)
  haveI : Module.Finite (R ⧸ m) (C ⧸ I) := Algebra.IsIntegral.finite
  haveI : IsArtinianRing (C ⧸ I) := IsArtinianRing.of_finite (R ⧸ m) (C ⧸ I)

  have hsub : {Q : PrimeSpectrum C | Q.asIdeal.comap (algebraMap R C) = m} ⊆
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    intro Q hQ
    have hIQ : I ≤ Q.asIdeal := by
      rw [hI, Ideal.map_le_iff_le_comap]
      exact le_of_eq hQ.symm
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ Q.asIdeal := by
      rwa [Ideal.mk_ker]
    refine ⟨⟨Q.asIdeal.map (Ideal.Quotient.mk I), ?_⟩, ?_⟩
    · exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    · ext1
      change (Q.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = Q.asIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left]
      rwa [← RingHom.ker_eq_comap_bot]
  exact (Set.finite_range _).subset hsub

universe u₁ u₂ u₃

theorem isAlgebraic_of_trdeg_eq (K : Type u₁) (R : Type u₂) (C : Type u₃) [Field K] [CommRing R]
    [IsDomain R] [CommRing C] [IsDomain C] [Algebra K R] [Algebra K C] [Algebra R C]
    [IsScalarTower K R C] [Algebra.FiniteType K R] (hinj : Function.Injective (algebraMap R C))
    (h : Cardinal.lift.{u₃} (Algebra.trdeg K R) = Cardinal.lift.{u₂} (Algebra.trdeg K C)) :
    Algebra.IsAlgebraic R C := by
  haveI : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr hinj
  haveI : FaithfulSMul K R :=
    (faithfulSMul_iff_algebraMap_injective K R).mpr (algebraMap K R).injective
  have hadd := lift_trdeg_add_eq K R C
  have hfin : Algebra.trdeg K R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  rw [← h] at hadd

  have hb : Cardinal.lift.{u₂} (Algebra.trdeg R C) = 0 := by
    have hfin' : Cardinal.lift.{u₃} (Algebra.trdeg K R) < Cardinal.aleph0 := by
      simpa using hfin
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin'
    rw [hn] at hadd
    by_contra hne
    have hpos : 1 ≤ Cardinal.lift.{u₂} (Algebra.trdeg R C) := Cardinal.one_le_iff_ne_zero.mpr hne
    have : (n : Cardinal) + 1 ≤ (n : Cardinal) + Cardinal.lift.{u₂} (Algebra.trdeg R C) :=
      add_le_add (le_refl _) hpos
    rw [hadd] at this
    have h' : ((n + 1 : ℕ) : Cardinal.{max u₂ u₃}) ≤ (n : Cardinal.{max u₂ u₃}) := by
      exact_mod_cast this
    exact absurd (Nat.cast_le.mp h') (by omega)
  have hb' : Algebra.trdeg R C = 0 := by
    simpa using hb
  exact trdeg_eq_zero_iff.mp hb'

end Alg

section Sections

variable {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))

def algK (U : A.Opens) : K →+* Γ(A, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top).hom

theorem map_comp_constantSections {U V : A.Opens} (i : V ≤ U) :
    (A.presheaf.map (homOfLE i).op).hom.comp (algK f U) = algK f V := by
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top ≫
    A.presheaf.map (homOfLE i).op).hom = _
  rw [Scheme.Hom.appLE_map]
  rfl

def algebraMapFunctionField [IrreducibleSpace A] : K →+* A.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ ⊤ le_top ≫
    A.presheaf.germ ⊤ (genericPoint A) trivial).hom

theorem germToFunctionField_comp_constantSections [IrreducibleSpace A] (U : A.Opens) [hU : Nonempty U] :
    (A.germToFunctionField U).hom.comp (algK f U) = algebraMapFunctionField f := by
  have hη : genericPoint A ∈ U :=
    ((genericPoint_spec A).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top ≫
    A.presheaf.germ U (genericPoint A) hη).hom = _
  rw [← Scheme.Hom.appLE_map f (le_top : (⊤ : A.Opens) ≤ f ⁻¹ᵁ ⊤) (homOfLE (le_top : U ≤ ⊤)).op,
    Category.assoc, TopCat.Presheaf.germ_res]
  rfl

theorem trdeg_sections_eq [IsIntegral A] (U : A.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := (algK f U).toAlgebra
    letI := (algebraMapFunctionField f).toAlgebra
    Algebra.trdeg K Γ(A, U) = Algebra.trdeg K A.functionField := by
  letI := (algK f U).toAlgebra
  letI := (algebraMapFunctionField f).toAlgebra
  haveI : IsScalarTower K Γ(A, U) A.functionField :=
    IsScalarTower.of_algebraMap_eq' (germToFunctionField_comp_constantSections f U).symm
  haveI := functionField_isFractionRing_of_isAffineOpen A U hU
  haveI : FaithfulSMul K Γ(A, U) :=
    (faithfulSMul_iff_algebraMap_injective K _).mpr (algebraMap K Γ(A, U)).injective
  haveI : FaithfulSMul Γ(A, U) A.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective Γ(A, U) _)
  have halg : Algebra.IsAlgebraic Γ(A, U) A.functionField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors Γ(A, U))
  have h0 : Algebra.trdeg Γ(A, U) (A.functionField : Type u) = 0 := trdeg_eq_zero_iff.mpr halg
  have hadd := trdeg_add_eq K Γ(A, U) (A := (A.functionField : Type u))
  rw [h0, add_zero] at hadd
  exact hadd

omit [Field K] in
theorem appLE_congr_hom {X Y : Scheme.{u}} {g g' : X ⟶ Y} (h : g = g') (U : Y.Opens) (V : X.Opens)
    (e : V ≤ g ⁻¹ᵁ U) (e' : V ≤ g' ⁻¹ᵁ U) : g.appLE U V e = g'.appLE U V e' := by
  subst h; rfl

variable (γ : A ⟶ A) (hγ : γ ≫ f = f)
include hγ

theorem appLE_comp_constantSections {U W : A.Opens} (e : W ≤ γ ⁻¹ᵁ U) :
    (γ.appLE U W e).hom.comp (algK f U) = algK f W := by
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ U le_top ≫ γ.appLE U W e).hom = _
  rw [Scheme.Hom.appLE_comp_appLE, appLE_congr_hom hγ ⊤ W _ le_top]
  rfl

omit hγ in

theorem appLE_injective [IsIntegral A] (hsurj : Function.Surjective γ) {U W : A.Opens} [hW : Nonempty W]
    (e : W ≤ γ ⁻¹ᵁ U) : Function.Injective (γ.appLE U W e).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : (A.presheaf.map (homOfLE e).op).hom (γ.app U x) = 0 := by
    rw [← hx]; rfl
  have h2 : γ.app U x = 0 := by
    rw [← (A.presheaf.map (homOfLE e).op).hom.map_zero] at h1
    exact map_injective_of_isIntegral A (homOfLE e) h1
  have h3 : γ ⁻¹ᵁ (A.basicOpen x) = ⊥ := by
    rw [Scheme.preimage_basicOpen, h2, Scheme.basicOpen_zero]
  have h4 : A.basicOpen x = ⊥ := by
    ext y
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨z, rfl⟩ := hsurj y
    have : z ∈ (γ ⁻¹ᵁ (A.basicOpen x) : A.Opens) := hy
    rw [h3] at this
    exact this
  exact (basicOpen_eq_bot_iff x).mp h4

theorem exists_forall_finite_fibre_inter [IsIntegral A] [LocallyOfFiniteType f] (hsurj : Function.Surjective γ)
    {U W : A.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) [Nonempty U] [Nonempty W]
    (e : W ≤ γ ⁻¹ᵁ U) :
    ∃ r : Γ(A, U), r ≠ 0 ∧ ∀ (y : A) (_ : y ∈ U), IsClosed ({y} : Set A) → y ∈ A.basicOpen r →
      {p : A | p ∈ W ∧ γ p = y}.Finite := by
  classical

  let φ : Γ(A, U) →+* Γ(A, W) := (γ.appLE U W e).hom
  letI : Algebra K Γ(A, U) := (algK f U).toAlgebra
  letI : Algebra K Γ(A, W) := (algK f W).toAlgebra
  letI : Algebra Γ(A, U) Γ(A, W) := φ.toAlgebra
  haveI : IsScalarTower K Γ(A, U) Γ(A, W) :=
    IsScalarTower.of_algebraMap_eq' (appLE_comp_constantSections f γ hγ e).symm

  haveI : LocallyOfFiniteType γ := by
    have : LocallyOfFiniteType (γ ≫ f) := by rw [hγ]; infer_instance
    exact locallyOfFiniteType_of_comp γ f
  have hft : φ.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType γ inferInstance ⟨U, hU⟩ ⟨W, hW⟩ e
  haveI : Algebra.FiniteType Γ(A, U) Γ(A, W) := hft
  have hftK : (algK f U).FiniteType := by
    have h1 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
        le_top
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective)
  haveI : Algebra.FiniteType K Γ(A, U) := hftK

  haveI : Algebra.IsAlgebraic Γ(A, U) Γ(A, W) := by
    refine isAlgebraic_of_trdeg_eq K Γ(A, U) Γ(A, W) (appLE_injective γ hsurj e) ?_
    letI : Algebra K A.functionField := (algebraMapFunctionField f).toAlgebra
    rw [trdeg_sections_eq f U hU, trdeg_sections_eq f W hW]
  obtain ⟨r, hr0, hfin⟩ := exists_ne_zero_forall_finite_liesOver Γ(A, U) Γ(A, W)
  refine ⟨r, hr0, fun y hyU hyc hyr => ?_⟩

  let m := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  have hm : m.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨y, hyU⟩ hyc
  have hrm : r ∉ m := by
    have h1 : hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) ∈ A.basicOpen r := by
      rw [hU.fromSpec_primeIdealOf]; exact hyr
    have h2 : hU.primeIdealOf ⟨y, hyU⟩ ∈ hU.fromSpec ⁻¹ᵁ (A.basicOpen r) := h1
    rw [hU.fromSpec_preimage_basicOpen] at h2
    exact h2
  have hF := hfin m hm hrm

  let Θ : {p : A | p ∈ W ∧ γ p = y} → PrimeSpectrum Γ(A, W) := fun p => hW.primeIdealOf ⟨p.1, p.2.1⟩
  have hΘinj : Function.Injective Θ := by
    intro p q hpq
    apply Subtype.ext
    have h := congrArg (fun P => (hW.fromSpec P : A)) hpq
    simpa only [Θ, hW.fromSpec_primeIdealOf] using h
  have hΘmem : ∀ p, Θ p ∈ {Q : PrimeSpectrum Γ(A, W) | Q.asIdeal.comap (algebraMap Γ(A, U) Γ(A, W)) = m} := by
    intro p
    change (PrimeSpectrum.comap φ (Θ p)).asIdeal = (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
    have key : hU.fromSpec (PrimeSpectrum.comap φ (Θ p)) = hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) := by
      rw [hU.fromSpec_primeIdealOf]
      change hU.fromSpec ((Spec.map (γ.appLE U W e)) (hW.primeIdealOf ⟨p.1, p.2.1⟩)) = y
      rw [← Scheme.Hom.comp_apply, hU.SpecMap_appLE_fromSpec γ hW e, Scheme.Hom.comp_apply,
        hW.fromSpec_primeIdealOf]
      exact p.2.2
    rw [hU.isOpenImmersion_fromSpec.base_open.injective key]
  have : Finite {p : A | p ∈ W ∧ γ p = y} := by
    haveI : Finite {Q : PrimeSpectrum Γ(A, W) | Q.asIdeal.comap (algebraMap Γ(A, U) Γ(A, W)) = m} :=
      hF.to_subtype
    exact Finite.of_injective (fun p => (⟨Θ p, hΘmem p⟩ : {Q : PrimeSpectrum Γ(A, W) |
      Q.asIdeal.comap (algebraMap Γ(A, U) Γ(A, W)) = m})) (fun p q h => hΘinj (congrArg Subtype.val h))
  exact Set.toFinite _

end Sections

section KPoints

variable {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))

theorem finiteType_algK [LocallyOfFiniteType f] {W : A.Opens} (hW : IsAffineOpen W) :
    (algK f W).FiniteType := by
  have h1 : (f.appLE ⊤ W le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩
      le_top
  exact h1.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective)

theorem exists_section_mem [IsAlgClosed K] [LocallyOfFiniteType f] (V : A.Opens)
    (hV : (V : Set A).Nonempty) :
    ∃ a : Spec (CommRingCat.of K) ⟶ A, a ≫ f = 𝟙 _ ∧ ∀ s, a s ∈ V := by
  classical
  obtain ⟨x, hxV⟩ := hV
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hxV
  haveI : Nonempty W := ⟨⟨x, hxW⟩⟩
  letI : Algebra K Γ(A, W) := (algK f W).toAlgebra
  haveI : Algebra.FiniteType K Γ(A, W) := finiteType_algK f hW
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal Γ(A, W)
  letI := Ideal.Quotient.field 𝔪
  haveI : Algebra.FiniteType K (Γ(A, W) ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪) (Ideal.Quotient.mkₐ_surjective K 𝔪)
  haveI : Module.Finite K (Γ(A, W) ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K _
  haveI : Algebra.IsIntegral K (Γ(A, W) ⧸ 𝔪) := Algebra.IsIntegral.of_finite K _
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Γ(A, W) ⧸ 𝔪)
  let eKS : K ≃+* Γ(A, W) ⧸ 𝔪 := RingEquiv.ofBijective (algebraMap K (Γ(A, W) ⧸ 𝔪)) hbij
  let ψ : Γ(A, W) →+* K := eKS.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)
  have hψ : ψ.comp (algK f W) = RingHom.id K := by
    ext c
    change eKS.symm (Ideal.Quotient.mk 𝔪 (algebraMap K Γ(A, W) c)) = c
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact eKS.symm_apply_apply c
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec, ?_, ?_⟩
  · rw [Category.assoc,
      ← (isAffineOpen_top (Spec (CommRingCat.of K))).SpecMap_appLE_fromSpec f hW le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, ← Spec.map_comp]
    have h : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ W le_top ≫ CommRingCat.ofHom ψ =
        𝟙 _ := by
      ext1
      change ψ.comp (algK f W) = RingHom.id K
      exact hψ
    rw [h, Spec.map_id]
  · intro s
    apply hWV
    change (Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec) s ∈ (W : Set A)
    rw [← hW.range_fromSpec, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩

end KPoints

section GroupLaw

open NeronModelInfra GoodReductionJacobian

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

def IsHom (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
    (L.mul t x y) ⊚ β = L.mul t (x ⊚ β) (y ⊚ β)

section Points

variable (L : RelativeGroupLaw K f)

theorem pull_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) (β : SchemeHomOver f f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (x ⊚ β) =
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) ⊚ β :=
  Subtype.ext (Category.assoc _ _ _).symm

theorem one_coe {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of K)))).1 := by
  have h := L.one_natural (𝟙 (Spec (CommRingCat.of K))) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm

theorem pull_one {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.one t) = L.one t' :=
  L.one_natural t t' ψ hψ

theorem pull_inv {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    {t' : T' ⟶ Spec (CommRingCat.of K)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x) =
      L.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := L.pointGroup t'
  have h1 : L.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = L.one t' := by
    rw [← L.mul_natural t t' ψ hψ, L.inv_mul_cancel, pull_one]
  change (GoodReductionJacobian.schemeHomOverComp ψ hψ (L.inv t x)) *
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = 1 at h1
  exact eq_inv_of_mul_eq_one_left h1

variable {L}
variable {β : SchemeHomOver f f} (hβ : IsHom L β)
include hβ

theorem hom_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) :
    (L.one t) ⊚ β = L.one t := by
  letI := L.pointGroup t
  have h : (L.one t) ⊚ β = L.mul t ((L.one t) ⊚ β) ((L.one t) ⊚ β) := by
    conv_lhs => rw [← L.one_mul t (L.one t)]
    exact hβ t _ _
  change (L.one t) ⊚ β = ((L.one t) ⊚ β) * ((L.one t) ⊚ β) at h
  exact (mul_eq_left.mp h.symm)

theorem hom_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f) :
    (L.inv t x) ⊚ β = L.inv t (x ⊚ β) := by
  letI := L.pointGroup t
  have h1 : L.mul t ((L.inv t x) ⊚ β) (x ⊚ β) = L.one t := by
    rw [← hβ, L.inv_mul_cancel, hom_one hβ]
  change ((L.inv t x) ⊚ β) * (x ⊚ β) = 1 at h1
  exact eq_inv_of_mul_eq_one_left h1

end Points

section Translate

variable (L : RelativeGroupLaw K f) {β : SchemeHomOver f f} (hβ : IsHom L β)
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (ξ : SchemeHomOver t f)

abbrev P₀ : Scheme.{u} := pullback (L.endKerStr β) t

abbrev P₁ : Scheme.{u} := pullback β.1 (ξ.1 ≫ β.1)

abbrev t₀ : P₀ L t (β := β) ⟶ Spec (CommRingCat.of K) := pullback.snd (L.endKerStr β) t ≫ t

abbrev t₁ : P₁ t ξ (β := β) ⟶ Spec (CommRingCat.of K) := pullback.snd β.1 (ξ.1 ≫ β.1) ≫ t

def k₀ : SchemeHomOver (t₀ L t (β := β)) f :=
  ⟨pullback.fst (L.endKerStr β) t ≫ L.endKerι β, by
    rw [Category.assoc, RelativeGroupLaw.endKerι_comp_base, pullback.condition]⟩

def x₀ : SchemeHomOver (t₀ L t (β := β)) f :=
  ⟨pullback.snd (L.endKerStr β) t ≫ ξ.1, by rw [Category.assoc, ξ.2]⟩

def q₁ : SchemeHomOver (t₁ t ξ (β := β)) f :=
  ⟨pullback.fst β.1 (ξ.1 ≫ β.1), by
    have h : pullback.fst β.1 (ξ.1 ≫ β.1) ≫ f = pullback.fst β.1 (ξ.1 ≫ β.1) ≫ (β.1 ≫ f) := by
      rw [β.2]
    rw [h, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, β.2, ξ.2]⟩

def x₁ : SchemeHomOver (t₁ t ξ (β := β)) f :=
  ⟨pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1, by rw [Category.assoc, ξ.2]⟩

theorem k₀_comp : (k₀ L t (β := β)) ⊚ β = L.one (t₀ L t (β := β)) := by
  apply Subtype.ext
  change (pullback.fst (L.endKerStr β) t ≫ L.endKerι β) ≫ β.1 = (L.one _).1
  rw [one_coe L (t₀ L t)]
  change _ = (pullback.snd (L.endKerStr β) t ≫ t) ≫ _
  rw [Category.assoc, RelativeGroupLaw.endKerι_comp, ← Category.assoc, pullback.condition,
    Category.assoc]

theorem q₁_comp : (q₁ t ξ (β := β)) ⊚ β = (x₁ t ξ (β := β)) ⊚ β := by
  apply Subtype.ext
  change pullback.fst β.1 (ξ.1 ≫ β.1) ≫ β.1 = (pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1) ≫ β.1
  rw [pullback.condition, Category.assoc]

include hβ

def Φ : P₀ L t (β := β) ⟶ P₁ t ξ (β := β) :=
  pullback.lift (L.mul _ (k₀ L t) (x₀ L t ξ)).1 (pullback.snd (L.endKerStr β) t) (by
    have h : (L.mul _ (k₀ L t (β := β)) (x₀ L t ξ)) ⊚ β = (x₀ L t ξ) ⊚ β := by
      rw [hβ, k₀_comp, L.one_mul]
    have h' := congrArg Subtype.val h
    change (L.mul _ (k₀ L t (β := β)) (x₀ L t ξ)).1 ≫ β.1 =
      (pullback.snd (L.endKerStr β) t ≫ ξ.1) ≫ β.1 at h'
    rw [h', Category.assoc])

@[reassoc (attr := simp)]
theorem Φ_fst : Φ L hβ t ξ ≫ pullback.fst β.1 (ξ.1 ≫ β.1) = (L.mul _ (k₀ L t) (x₀ L t ξ)).1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem Φ_snd : Φ L hβ t ξ ≫ pullback.snd β.1 (ξ.1 ≫ β.1) = pullback.snd (L.endKerStr β) t :=
  pullback.lift_snd _ _ _

def c : P₁ t ξ (β := β) ⟶ L.endKer β :=
  pullback.lift (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 (t₁ t ξ (β := β)) (by
    have h : (L.mul _ (q₁ t ξ (β := β)) (L.inv _ (x₁ t ξ))) ⊚ β = L.one _ := by
      rw [hβ, hom_inv hβ, q₁_comp]
      letI := L.pointGroup (t₁ t ξ (β := β))
      change ((x₁ t ξ (β := β)) ⊚ β) * ((x₁ t ξ (β := β)) ⊚ β)⁻¹ = 1
      exact mul_inv_cancel _
    have h' := congrArg Subtype.val h
    change (L.mul _ (q₁ t ξ (β := β)) (L.inv _ (x₁ t ξ))).1 ≫ β.1 = (L.one _).1 at h'
    rw [h', one_coe L])

@[reassoc (attr := simp)]
theorem c_fst : c L hβ t ξ ≫ L.endKerι β = (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem c_snd : c L hβ t ξ ≫ L.endKerStr β = t₁ t ξ (β := β) :=
  pullback.lift_snd _ _ _

def Ψ : P₁ t ξ (β := β) ⟶ P₀ L t (β := β) :=
  pullback.lift (c L hβ t ξ) (pullback.snd β.1 (ξ.1 ≫ β.1)) (by rw [c_snd])

@[reassoc (attr := simp)]
theorem Ψ_fst : Ψ L hβ t ξ ≫ pullback.fst (L.endKerStr β) t = c L hβ t ξ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem Ψ_snd : Ψ L hβ t ξ ≫ pullback.snd (L.endKerStr β) t = pullback.snd β.1 (ξ.1 ≫ β.1) :=
  pullback.lift_snd _ _ _

theorem Ψ_t₀ : Ψ L hβ t ξ ≫ t₀ L t (β := β) = t₁ t ξ (β := β) := by
  rw [← Category.assoc, Ψ_snd]

theorem Ψ_pull_k₀ :
    GoodReductionJacobian.schemeHomOverComp (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (k₀ L t) =
      L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ)) := by
  apply Subtype.ext
  change Ψ L hβ t ξ ≫ (pullback.fst (L.endKerStr β) t ≫ L.endKerι β) = _
  rw [← Category.assoc, Ψ_fst, c_fst]

theorem Ψ_pull_x₀ :
    GoodReductionJacobian.schemeHomOverComp (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (x₀ L t ξ) = x₁ t ξ := by
  apply Subtype.ext
  change Ψ L hβ t ξ ≫ (pullback.snd (L.endKerStr β) t ≫ ξ.1) = pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1
  rw [← Category.assoc, Ψ_snd]

theorem Ψ_Φ : Ψ L hβ t ξ ≫ Φ L hβ t ξ = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Φ_fst, Category.id_comp]
    have h := L.mul_natural _ _ (Ψ L hβ t ξ) (Ψ_t₀ L hβ t ξ) (k₀ L t) (x₀ L t ξ)
    have h' := congrArg Subtype.val h
    change Ψ L hβ t ξ ≫ (L.mul _ (k₀ L t) (x₀ L t ξ)).1 = _ at h'
    rw [h', Ψ_pull_k₀, Ψ_pull_x₀]
    letI := L.pointGroup (t₁ t ξ (β := β))
    change ((q₁ t ξ (β := β)) * (x₁ t ξ (β := β))⁻¹ * (x₁ t ξ (β := β))).1 = _
    rw [inv_mul_cancel_right]
    rfl
  · rw [Category.assoc, Φ_snd, Ψ_snd, Category.id_comp]

theorem Φ_t₁ : Φ L hβ t ξ ≫ t₁ t ξ (β := β) = t₀ L t (β := β) := by
  rw [← Category.assoc, Φ_snd]

theorem Φ_pull_q₁ :
    GoodReductionJacobian.schemeHomOverComp (Φ L hβ t ξ) (Φ_t₁ L hβ t ξ) (q₁ t ξ) =
      L.mul _ (k₀ L t) (x₀ L t ξ) := by
  apply Subtype.ext
  change Φ L hβ t ξ ≫ pullback.fst β.1 (ξ.1 ≫ β.1) = _
  rw [Φ_fst]

theorem Φ_pull_x₁ :
    GoodReductionJacobian.schemeHomOverComp (Φ L hβ t ξ) (Φ_t₁ L hβ t ξ) (x₁ t ξ) = x₀ L t ξ := by
  apply Subtype.ext
  change Φ L hβ t ξ ≫ (pullback.snd β.1 (ξ.1 ≫ β.1) ≫ ξ.1) = pullback.snd (L.endKerStr β) t ≫ ξ.1
  rw [← Category.assoc, Φ_snd]

theorem Φ_Ψ : Φ L hβ t ξ ≫ Ψ L hβ t ξ = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Ψ_fst, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, c_fst]
      have h := L.mul_natural _ _ (Φ L hβ t ξ) (Φ_t₁ L hβ t ξ) (q₁ t ξ) (L.inv _ (x₁ t ξ))
      have h' := congrArg Subtype.val h
      change Φ L hβ t ξ ≫ (L.mul _ (q₁ t ξ) (L.inv _ (x₁ t ξ))).1 = _ at h'
      rw [h', pull_inv, Φ_pull_q₁, Φ_pull_x₁]
      letI := L.pointGroup (t₀ L t (β := β))
      change ((k₀ L t (β := β)) * (x₀ L t ξ) * (x₀ L t ξ)⁻¹).1 = _
      rw [mul_inv_cancel_right]
      rfl
    · rw [Category.assoc, c_snd, Φ_t₁, pullback.condition]
  · rw [Category.assoc, Ψ_snd, Φ_snd, Category.id_comp]

theorem Φ_injective : Function.Injective (Φ L hβ t ξ) := by
  intro z z' h
  have h1 := congrArg (Ψ L hβ t ξ) h
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Φ_Ψ] at h1
  exact h1

end Translate

end GroupLaw

section Main

open NeronModelInfra GoodReductionJacobian

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

omit [IsAlgClosed K] in

theorem exists_open_forall_finite_fibre [IsIntegral A] [IsProper f] (γ : A ⟶ A) (hγ : γ ≫ f = f)
    (hsurj : Function.Surjective γ) :
    ∃ V : A.Opens, (V : Set A).Nonempty ∧ ∀ y ∈ V, IsClosed ({y} : Set A) → (γ ⁻¹' {y}).Finite := by
  classical
  haveI : IsProper γ := by
    have : IsProper (γ ≫ f) := by rw [hγ]; infer_instance
    exact IsProper.of_comp γ f

  haveI : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact (IrreducibleSpace.toNonempty (X := A)).elim fun a => h.elim a
  obtain ⟨x₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨U, hU, hx₀U, -⟩ := exists_isAffineOpen_mem_and_subset (x := x₀) (U := ⊤) trivial
  haveI : Nonempty U := ⟨⟨x₀, hx₀U⟩⟩

  have hc : IsCompact ((γ ⁻¹ᵁ U : A.Opens) : Set A) :=
    QuasiCompact.isCompact_preimage (f := γ) _ U.isOpen hU.isCompact
  obtain ⟨S, hSfin, hSU⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp hc
  haveI : Finite S := hSfin.to_subtype
  have hWle : ∀ W : S, (W.1.1 : A.Opens) ≤ γ ⁻¹ᵁ U := by
    intro W
    rw [hSU]
    exact le_iSup₂ (f := fun (i : A.affineOpens) (_ : i ∈ S) => (i : A.Opens)) W.1 W.2
  have key : ∀ W : S, ∃ r : Γ(A, U), r ≠ 0 ∧ ∀ (y : A) (_ : y ∈ U), IsClosed ({y} : Set A) →
      y ∈ A.basicOpen r → {p : A | p ∈ (W.1.1 : A.Opens) ∧ γ p = y}.Finite := by
    intro W
    by_cases hne : ((W.1.1 : A.Opens) : Set A).Nonempty
    · obtain ⟨w, hw⟩ := hne
      haveI : Nonempty (W.1.1 : A.Opens) := ⟨⟨w, hw⟩⟩
      exact exists_forall_finite_fibre_inter f γ hγ hsurj hU W.1.2 (hWle W)
    · refine ⟨1, one_ne_zero, fun y _ _ _ => ?_⟩
      have h0 : {p : A | p ∈ (W.1.1 : A.Opens) ∧ γ p = y} = ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hp
        exact absurd ⟨p, hp⟩ hne
      rw [h0]; exact Set.finite_empty
  choose r hr0 hrfin using key
  haveI : Fintype S := Fintype.ofFinite S
  let rr : Γ(A, U) := ∏ W : S, r W
  have hrr0 : rr ≠ 0 := Finset.prod_ne_zero_iff.mpr fun W _ => hr0 W
  have hrrle : ∀ W : S, A.basicOpen rr ≤ A.basicOpen (r W) := by
    intro W
    have h : rr = r W * ∏ W' ∈ Finset.univ.erase W, r W' := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ W)]
    rw [h, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨A.basicOpen rr, ?_, ?_⟩
  · rw [Set.nonempty_iff_ne_empty]
    intro h
    apply hrr0
    rw [← basicOpen_eq_bot_iff]
    exact Opens.ext h
  · intro y hy hyc
    have hyU : y ∈ U := A.basicOpen_le rr hy
    have hsub : γ ⁻¹' {y} ⊆ ⋃ W : S, {p : A | p ∈ (W.1.1 : A.Opens) ∧ γ p = y} := by
      intro p hp
      have hp' : γ p = y := hp
      have hpU : p ∈ (γ ⁻¹ᵁ U : A.Opens) := by
        change γ p ∈ U; rw [hp']; exact hyU
      rw [hSU] at hpU
      obtain ⟨W, hW⟩ := Opens.mem_iSup.mp hpU
      obtain ⟨hWS, hpW⟩ := Opens.mem_iSup.mp hW
      exact Set.mem_iUnion.mpr ⟨⟨W, hWS⟩, hpW, hp'⟩
    exact (Set.finite_iUnion fun W => hrfin W y hyU hyc (hrrle W hy)).subset hsub

theorem isFinite_endKerStr (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    {γ : SchemeHomOver f f} (hγ : IsHom L γ) (hsurj : Function.Surjective γ.1) :
    IsFinite (L.endKerStr γ) := by
  classical
  haveI : IsProper f := hA.proper
  haveI : IsIntegral A := AbelianSchemePropertyBundle.isIntegral_of_field hA
  haveI : IsProper γ.1 := by
    have : IsProper (γ.1 ≫ f) := by rw [γ.2]; infer_instance
    exact IsProper.of_comp γ.1 f

  obtain ⟨V, hVne, hVfin⟩ := exists_open_forall_finite_fibre (f := f) γ.1 γ.2 hsurj

  have hVne' : ((γ.1 ⁻¹ᵁ V : A.Opens) : Set A).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨w, rfl⟩ := hsurj v
    exact ⟨w, hv⟩
  obtain ⟨a, haf, haV⟩ := exists_section_mem f (γ.1 ⁻¹ᵁ V) hVne'
  let pt : Spec (CommRingCat.of K) := default
  let y : A := γ.1 (a pt)
  have hyV : y ∈ V := haV pt

  haveI hci : IsClosedImmersion (a ≫ γ.1) := by
    have : IsClosedImmersion ((a ≫ γ.1) ≫ f) := by
      rw [Category.assoc, γ.2, haf]; infer_instance
    exact IsClosedImmersion.of_comp (a ≫ γ.1) f
  have hrange : Set.range (a ≫ γ.1) = {y} := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      rw [Subsingleton.elim s pt, Scheme.Hom.comp_apply]; rfl
    · rintro rfl
      exact ⟨pt, by rw [Scheme.Hom.comp_apply]⟩
  have hyc : IsClosed ({y} : Set A) := by
    rw [← hrange]
    exact (a ≫ γ.1).isClosedEmbedding.isClosed_range
  have hfin : (γ.1 ⁻¹' {y}).Finite := hVfin y hyV hyc

  let ξ : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f := ⟨a, by rw [haf]⟩
  haveI : Finite (P₁ (𝟙 _) ξ (β := γ)) := by
    have hinj : Function.Injective (pullback.fst γ.1 (ξ.1 ≫ γ.1)) :=
      (pullback.fst γ.1 (ξ.1 ≫ γ.1)).isClosedEmbedding.injective
    have hsub : Set.range (pullback.fst γ.1 (ξ.1 ≫ γ.1)) ⊆ γ.1 ⁻¹' {y} := by
      rintro _ ⟨z, rfl⟩
      change γ.1 (pullback.fst γ.1 (ξ.1 ≫ γ.1) z) = y
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
        Subsingleton.elim (pullback.snd γ.1 (ξ.1 ≫ γ.1) z) pt]
      rfl
    haveI : Finite (Set.range (pullback.fst γ.1 (ξ.1 ≫ γ.1))) := (hfin.subset hsub).to_subtype
    exact Finite.of_injective_finite_range hinj

  haveI : Finite (P₀ L (𝟙 _) (β := γ)) := Finite.of_injective _ (Φ_injective L hγ (𝟙 _) ξ)
  haveI : Finite (L.endKer γ) := by
    refine Finite.of_surjective (pullback.fst (L.endKerStr γ) (𝟙 (Spec (CommRingCat.of K)))) ?_
    intro z
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := L.endKerStr γ)
      (g := 𝟙 (Spec (CommRingCat.of K))) z ((L.endKerStr γ) z) (by rfl)
    exact ⟨w, hw⟩

  haveI : LocallyOfFiniteType γ.1 := inferInstance
  haveI : IsProper (L.endKerStr γ) :=
    MorphismProperty.pullback_snd (P := @IsProper) γ.1 _ inferInstance
  haveI : LocallyOfFiniteType (L.endKerStr γ) :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) γ.1 _ inferInstance
  haveI : LocallyQuasiFinite (L.endKerStr γ) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end Main

end IsogenySurjectiveEndFiniteKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    [Surjective γ.1] :
    IsFinite (L.endKerStr γ) :=
  IsogenySurjectiveEndFiniteKernel.isFinite_endKerStr L hA (fun t x y => hγ t x y) γ.1.surjective

end
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_of_surjective
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_endKerStr_of_surjective
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    [Surjective γ.1] :
    IsFinite (L.endKerStr γ) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite"

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SerreGlobalGeneration

open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

section Res

variable {M : X.Modules}

def rM (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op m

def rX {U V : X.Opens} (h : V ≤ U) (g : Γ(X, U)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op g

lemma moduleRestrict_def {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) : rM M h m = M.presheaf.map (homOfLE h).op m := rfl

lemma functionRestrict_def {U V : X.Opens} (h : V ≤ U) (g : Γ(X, U)) : rX h g = X.presheaf.map (homOfLE h).op g := rfl

lemma moduleRes_moduleRes {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (m : Γ(M, U)) :
    rM M h₂ (rM M h₁ m) = rM M (h₂.trans h₁) m := by
  change (M.presheaf.map _ ≫ M.presheaf.map _) m = _
  rw [← M.presheaf.map_comp]
  rfl

lemma functionRestrict_trans {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (g : Γ(X, U)) :
    rX h₂ (rX h₁ g) = rX (h₂.trans h₁) g := by
  change (X.presheaf.map _ ≫ X.presheaf.map _) g = _
  rw [← X.presheaf.map_comp]
  rfl

lemma moduleRes_refl {U : X.Opens} (h : U ≤ U) (m : Γ(M, U)) : rM M h m = m := by
  change M.presheaf.map (homOfLE h).op m = m
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op U)), M.presheaf.map_id]
  rfl

lemma functionRestrict_refl {U : X.Opens} (h : U ≤ U) (g : Γ(X, U)) : rX h g = g := by
  change X.presheaf.map (homOfLE h).op g = g
  rw [Subsingleton.elim (homOfLE h).op (𝟙 (op U)), X.presheaf.map_id]
  rfl

lemma rM_smul {U V : X.Opens} (h : V ≤ U) (g : Γ(X, U)) (m : Γ(M, U)) :
    rM M h (g • m) = rX h g • rM M h m :=
  Scheme.Modules.map_smul M _ g m

lemma rM_add {U V : X.Opens} (h : V ≤ U) (m m' : Γ(M, U)) :
    rM M h (m + m') = rM M h m + rM M h m' := map_add _ _ _

lemma moduleRes_sub {U V : X.Opens} (h : V ≤ U) (m m' : Γ(M, U)) :
    rM M h (m - m') = rM M h m - rM M h m' := map_sub _ _ _

lemma moduleRes_zero {U V : X.Opens} (h : V ≤ U) : rM M h (0 : Γ(M, U)) = 0 := map_zero _

lemma functionRestrict_mul {U V : X.Opens} (h : V ≤ U) (g g' : Γ(X, U)) : rX h (g * g') = rX h g * rX h g' :=
  map_mul _ _ _

lemma functionRestrict_pow {U V : X.Opens} (h : V ≤ U) (g : Γ(X, U)) (n : ℕ) : rX h (g ^ n) = rX h g ^ n :=
  map_pow _ _ _

lemma functionRestrict_one {U V : X.Opens} (h : V ≤ U) : rX h (1 : Γ(X, U)) = 1 := map_one _

lemma moduleRestrict_injective_of_eq {U V : X.Opens} (e : V = U) (h : V ≤ U) : Function.Injective (rM M h) := by
  subst e
  intro a b hab
  rwa [moduleRes_refl, moduleRes_refl] at hab

lemma tensorPowSection_smul' {L : X.Modules} {U : X.Opens} (g : Γ(X, U)) (s : Γ(L, U)) (n : ℕ) :
    tensorPowSection (g • s) n = g ^ n • tensorPowSection s n := by
  induction n with
  | zero => rw [tensorPowSection_zero, tensorPowSection_zero, pow_zero, one_smul]
  | succ n ih =>
    rw [tensorPowSection_succ, tensorPowSection_succ, ih, tensorSections_smul_left,
      tensorSections_smul_right, smul_smul, pow_succ]
    rfl

lemma tensorSections_sub_left {L N' : X.Modules} {U : X.Opens} (s s' : Γ(L, U)) (t : Γ(N', U)) :
    tensorSections (s - s') t = tensorSections s t - tensorSections s' t := by
  rw [sub_eq_add_neg, tensorSections_add_left, tensorSections_neg_left, ← sub_eq_add_neg]

lemma moduleRestrict_tensorSections {L N' : X.Modules} {U V : X.Opens} (h : V ≤ U) (s : Γ(L, U)) (t : Γ(N', U)) :
    rM (L ⊗ N') h (tensorSections s t) = tensorSections (rM L h s) (rM N' h t) :=
  map_homOfLE_tensorSections h s t

lemma moduleRestrict_tensorPowSection {L : X.Modules} {U V : X.Opens} (h : V ≤ U) (s : Γ(L, U)) (n : ℕ) :
    rM (L.tensorPow n) h (tensorPowSection s n) = tensorPowSection (rM L h s) n :=
  map_tensorPowSection (homOfLE h) s n

lemma isFrameOn_of_isFrameOn_restrict {U U' V : X.Opens} {s : Γ(M, U)} (h : U' ≤ U) (hV : V ≤ U')
    (hs : IsFrameOn (rM M h s) V) : IsFrameOn s V := by
  intro W hWU hWV
  have e : M.presheaf.map (homOfLE hWU).op s = M.presheaf.map (homOfLE (hWV.trans hV)).op (rM M h s) :=
    (moduleRes_moduleRes h (hWV.trans hV) s).symm
  simp only [e]
  exact hs (hWV.trans hV) hWV

lemma frame_unit_smul {U V : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s V) {c : Γ(X, U)}
    (hc : IsUnit c) : IsFrameOn (c • s) V := by
  intro W hWU hWV
  have e : M.presheaf.map (homOfLE hWU).op (c • s) = rX hWU c • M.presheaf.map (homOfLE hWU).op s :=
    Scheme.Modules.map_smul M _ c s
  simp only [e]
  have hcu : IsUnit (rX hWU c) := hc.map (X.presheaf.map (homOfLE hWU).op).hom
  have : (fun a : Γ(X, W) => a • (rX hWU c • M.presheaf.map (homOfLE hWU).op s)) =
      (fun a : Γ(X, W) => a • M.presheaf.map (homOfLE hWU).op s) ∘ fun a => a * rX hWU c := by
    funext a
    simp only [Function.comp_apply, mul_smul]
  rw [this]
  exact (hs hWU hWV).comp (Units.mulRight hcu.unit).bijective

end Res

section Charts

variable {R : Type u} [CommRing R] {H : X.Modules} {N : ℕ} {f : X ⟶ Spec (.of R)}
  (𝔓 : H.ProjPresentation f N)

abbrev U (i : Fin (N + 1)) : X.Opens := ProjSpace.pullbackChart 𝔓.toProj i

abbrev u (i j : Fin (N + 1)) : Γ(X, U 𝔓 i) := ProjSpace.frameUnit 𝔓.toProj i j

abbrev σU (i : Fin (N + 1)) : Γ(H, U 𝔓 i) := rM H le_top (𝔓.σ i)

lemma frame_σ (i : Fin (N + 1)) : IsFrameOn (𝔓.σ i) (U 𝔓 i) := fun W _ hWi => 𝔓.frame i W hWi

lemma frame_σU (i : Fin (N + 1)) : IsFrameOn (σU 𝔓 i) (U 𝔓 i) := (frame_σ 𝔓 i).map (homOfLE le_top)

lemma u_smul_σU (i j : Fin (N + 1)) : u 𝔓 i j • σU 𝔓 i = rM H (le_top : U 𝔓 i ≤ ⊤) (𝔓.σ j) :=
  𝔓.app_ratio_smul i j

lemma u_self (i : Fin (N + 1)) : u 𝔓 i i = 1 := ProjSpace.frameUnit_self _ i

lemma exists_mem_U (x : X) : ∃ i, x ∈ U 𝔓 i := by
  have hcov := (ProjSpace.stdCover R N).iSup_eq_top
  have hx : 𝔓.toProj.base x ∈ (⊤ : Opens _) := trivial
  rw [← hcov, Opens.mem_iSup] at hx
  obtain ⟨j, hj⟩ := hx
  exact ⟨j.down, hj⟩

lemma iSup_U : ⨆ i, U 𝔓 i = ⊤ :=
  top_le_iff.1 fun x _ => Opens.mem_iSup.2 (exists_mem_U 𝔓 x)

lemma cocycle (i j j' : Fin (N + 1)) :
    rX (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (u 𝔓 j' j) * rX inf_le_left (u 𝔓 j i) =
      rX inf_le_right (u 𝔓 j' i) := by
  have hle : U 𝔓 j ⊓ U 𝔓 j' ≤ ProjSpace.pullbackOverlap 𝔓.toProj j' j := by
    rw [ProjSpace.pullbackOverlap_eq_inf]; exact le_inf inf_le_right inf_le_left
  have key := congrArg (rX hle) (ProjSpace.frameUnit_cocycle 𝔓.toProj j' j i)
  rw [functionRestrict_mul] at key
  change rX hle (rX _ _) * rX hle (rX _ _) = rX hle (rX _ _) at key
  rw [functionRestrict_trans, functionRestrict_trans, functionRestrict_trans] at key
  exact key

lemma isUnit_u (i j : Fin (N + 1)) : IsUnit (rX (inf_le_left : U 𝔓 i ⊓ U 𝔓 j ≤ U 𝔓 i) (u 𝔓 i j)) := by
  have hle : U 𝔓 i ⊓ U 𝔓 j ≤ ProjSpace.pullbackOverlap 𝔓.toProj i j := by
    rw [ProjSpace.pullbackOverlap_eq_inf]
  have key := (ProjSpace.isUnit_restrictFun_frameUnit 𝔓.toProj i j).map (X.presheaf.map (homOfLE hle).op).hom
  change IsUnit (rX hle (rX _ _)) at key
  rwa [functionRestrict_trans] at key

private lemma _root_.SerreGlobalGeneration.isUnit_res_basicOpen {V : X.Opens} (r : Γ(X, V)) : IsUnit (rX (X.basicOpen_le r) r) :=
  RingedSpace.isUnit_res_basicOpen _ r

p2m_export "SerreGlobalGeneration" "isUnit_res_basicOpen"

lemma basicOpen_u (j i : Fin (N + 1)) : X.basicOpen (u 𝔓 j i) = U 𝔓 j ⊓ U 𝔓 i := by
  apply le_antisymm
  ·
    intro x hx
    refine ⟨X.basicOpen_le _ hx, ?_⟩
    have hB : X.basicOpen (u 𝔓 j i) ≤ U 𝔓 j := X.basicOpen_le _
    have hfr : IsFrameOn (rM H (hB.trans le_top) (𝔓.σ i)) (X.basicOpen (u 𝔓 j i)) := by
      have e : rM H (hB.trans le_top) (𝔓.σ i) = rX hB (u 𝔓 j i) • rM H (hB.trans le_top) (𝔓.σ j) := by
        rw [← moduleRes_moduleRes le_top hB, ← u_smul_σU, rM_smul, moduleRes_moduleRes]
      rw [e]
      exact frame_unit_smul (((frame_σ 𝔓 j).map (homOfLE (hB.trans le_top))).mono hB)
        (isUnit_res_basicOpen _)
    refine (𝔓.mem_preimage_basicOpen_iff i x).2 ⟨X.basicOpen (u 𝔓 j i), hx, fun V hV => ?_⟩
    have := hfr hV hV
    have e : H.presheaf.map (homOfLE hV).op (rM H (hB.trans le_top) (𝔓.σ i)) =
        H.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (𝔓.σ i) := moduleRes_moduleRes _ _ _
    simpa only [e] using this
  · intro x hx
    have hu := isUnit_u 𝔓 j i
    have e := X.basicOpen_of_isUnit hu
    rw [functionRestrict_def, Scheme.basicOpen_res] at e
    exact ((le_of_eq e.symm) hx).2

lemma basicOpen_u_le (j i : Fin (N + 1)) : X.basicOpen (u 𝔓 j i) ≤ U 𝔓 i := by
  rw [basicOpen_u]; exact inf_le_right

lemma basicOpen_u_self (i : Fin (N + 1)) : X.basicOpen (u 𝔓 i i) = U 𝔓 i := by
  rw [basicOpen_u]; exact inf_idem _

variable [IsAffineHom 𝔓.toProj]

lemma affU (i : Fin (N + 1)) : IsAffineOpen (U 𝔓 i) := ProjSpace.isAffineOpen_pullbackChart _ i

lemma isAffineOpen_chart_inf_chart₂ (i j : Fin (N + 1)) : IsAffineOpen (U 𝔓 i ⊓ U 𝔓 j) := by
  rw [← ProjSpace.pullbackOverlap_eq_inf]; exact ProjSpace.isAffineOpen_pullbackOverlap _ i j

include 𝔓 in
omit [IsAffineHom 𝔓.toProj] in

lemma isInvertible_H : Scheme.Modules.IsInvertible H :=
  ⟨fun x => by
    obtain ⟨i, hi⟩ := exists_mem_U 𝔓 x
    exact ⟨U 𝔓 i, hi, (frame_σU 𝔓 i).nonempty_pullback_iso_unit (U 𝔓 i) le_rfl le_rfl⟩⟩

end Charts

section Ext

variable {R : Type u} [CommRing R] {H : X.Modules} {N : ℕ} {f : X ⟶ Spec (.of R)}
  (𝔓 : H.ProjPresentation f N) [IsAffineHom 𝔓.toProj]
  (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)

omit [IsAffineHom 𝔓.toProj] in

lemma σU_overlap (j j' : Fin (N + 1)) :
    rM H (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (σU 𝔓 j) =
      rX (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (u 𝔓 j' j) •
        rM H (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (σU 𝔓 j') := by
  rw [moduleRes_moduleRes, ← rM_smul, u_smul_σU, moduleRes_moduleRes]

include hL in

lemma numerators (i : Fin (N + 1)) (m : Γ(L, U 𝔓 i)) :
    ∃ (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)), ∀ j,
      rM L (X.basicOpen_le (u 𝔓 j i)) (m' j) =
        rX (X.basicOpen_le (u 𝔓 j i)) (u 𝔓 j i ^ k) • rM L (basicOpen_u_le 𝔓 j i) m := by
  have h1 : ∀ j, ∃ (k : ℕ) (y : Γ(L, U 𝔓 j)), rM L (X.basicOpen_le (u 𝔓 j i)) y =
      rX (X.basicOpen_le (u 𝔓 j i)) (u 𝔓 j i ^ k) • rM L (basicOpen_u_le 𝔓 j i) m := fun j =>
    (isLocalization_basicOpen_of_locallyTrivial L hL.exists_trivialization ⟨U 𝔓 j, affU 𝔓 j⟩
      (u 𝔓 j i)).1 (rM L (basicOpen_u_le 𝔓 j i) m)
  choose k y hy using h1
  refine ⟨Finset.univ.sup k, fun j => u 𝔓 j i ^ (Finset.univ.sup k - k j) • y j, fun j => ?_⟩
  rw [rM_smul, hy j, smul_smul, ← functionRestrict_mul, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup (f := k) (Finset.mem_univ j))]

omit [IsAffineHom 𝔓.toProj] in

def disc (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)) (j j' : Fin (N + 1)) : Γ(L, U 𝔓 j ⊓ U 𝔓 j') :=
  rX (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (u 𝔓 j' j ^ k) •
      rM L (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (m' j) -
    rM L (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (m' j')

omit [IsAffineHom 𝔓.toProj] in

lemma disc_vanish (i : Fin (N + 1)) (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)) (m : Γ(L, U 𝔓 i))
    (hm' : ∀ j, rM L (X.basicOpen_le (u 𝔓 j i)) (m' j) =
      rX (X.basicOpen_le (u 𝔓 j i)) (u 𝔓 j i ^ k) • rM L (basicOpen_u_le 𝔓 j i) m)
    (j j' : Fin (N + 1)) :
    rM L (X.basicOpen_le (rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i)))
      (disc 𝔓 L k m' j j') = 0 := by
  have hTO : X.basicOpen (rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i)) ≤ U 𝔓 j ⊓ U 𝔓 j' :=
    X.basicOpen_le _
  have hTB : X.basicOpen (rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i)) ≤
      X.basicOpen (u 𝔓 j i) := by
    rw [functionRestrict_def, Scheme.basicOpen_res]; exact inf_le_right
  have hTi : X.basicOpen (rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i)) ≤ U 𝔓 i :=
    hTB.trans (basicOpen_u_le 𝔓 j i)
  have hTB' : X.basicOpen (rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i)) ≤
      X.basicOpen (u 𝔓 j' i) := by
    rw [basicOpen_u]; exact le_inf (hTO.trans inf_le_right) hTi
  have e1 : rM L (hTO.trans inf_le_left) (m' j) =
      rX (hTO.trans inf_le_left) (u 𝔓 j i) ^ k • rM L hTi m := by
    have := congrArg (rM L hTB) (hm' j)
    rw [moduleRes_moduleRes, rM_smul, moduleRes_moduleRes, functionRestrict_trans, functionRestrict_pow] at this
    exact this
  have e2 : rM L (hTO.trans inf_le_right) (m' j') =
      rX (hTO.trans inf_le_right) (u 𝔓 j' i) ^ k • rM L hTi m := by
    have := congrArg (rM L hTB') (hm' j')
    rw [moduleRes_moduleRes, rM_smul, moduleRes_moduleRes, functionRestrict_trans, functionRestrict_pow] at this
    exact this
  have e3 : rX (hTO.trans inf_le_right) (u 𝔓 j' j) * rX (hTO.trans inf_le_left) (u 𝔓 j i) =
      rX (hTO.trans inf_le_right) (u 𝔓 j' i) := by
    have := congrArg (rX hTO) (cocycle 𝔓 i j j')
    rw [functionRestrict_mul, functionRestrict_trans, functionRestrict_trans, functionRestrict_trans] at this
    exact this
  rw [disc, moduleRes_sub, rM_smul, moduleRes_moduleRes, moduleRes_moduleRes, functionRestrict_trans, functionRestrict_pow, e1, e2, ← e3, smul_smul, ← mul_pow,
    sub_self]

include hL in

lemma killers (i : Fin (N + 1)) (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)) (m : Γ(L, U 𝔓 i))
    (hm' : ∀ j, rM L (X.basicOpen_le (u 𝔓 j i)) (m' j) =
      rX (X.basicOpen_le (u 𝔓 j i)) (u 𝔓 j i ^ k) • rM L (basicOpen_u_le 𝔓 j i) m) :
    ∃ e : ℕ, ∀ j j',
      rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i) ^ e • disc 𝔓 L k m' j j' = 0 := by
  have h : ∀ j j', ∃ e : ℕ,
      rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i) ^ e • disc 𝔓 L k m' j j' = 0 :=
    fun j j' => (isLocalization_basicOpen_of_locallyTrivial L hL.exists_trivialization
      ⟨U 𝔓 j ⊓ U 𝔓 j', isAffineOpen_chart_inf_chart₂ 𝔓 j j'⟩ _).2 _ (disc_vanish 𝔓 L i k m' m hm' j j')
  choose e he using h
  refine ⟨Finset.univ.sup fun p : Fin (N + 1) × Fin (N + 1) => e p.1 p.2, fun j j' => ?_⟩
  have hle : e j j' ≤ Finset.univ.sup fun p : Fin (N + 1) × Fin (N + 1) => e p.1 p.2 :=
    Finset.le_sup (f := fun p : Fin (N + 1) × Fin (N + 1) => e p.1 p.2) (Finset.mem_univ (j, j'))
  rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, he, smul_zero]

omit [IsAffineHom 𝔓.toProj] in

def tloc (i : Fin (N + 1)) (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)) (n : ℕ) (j : Fin (N + 1)) :
    Γ(L ⊗ H.tensorPow n, U 𝔓 j) :=
  u 𝔓 j i ^ (n - k) • tensorSections (m' j) (tensorPowSection (σU 𝔓 j) n)

omit [IsAffineHom 𝔓.toProj] in

lemma localTwistedSection_agree_on_inf (i : Fin (N + 1)) (k : ℕ) (m' : ∀ j, Γ(L, U 𝔓 j)) (e : ℕ)
    (he : ∀ j j', rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i) ^ e • disc 𝔓 L k m' j j' = 0)
    (n : ℕ) (hn : k + e ≤ n) (j j' : Fin (N + 1)) :
    rM (L ⊗ H.tensorPow n) (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (tloc 𝔓 L i k m' n j) =
      rM (L ⊗ H.tensorPow n) inf_le_right (tloc 𝔓 L i k m' n j') := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + e + d := ⟨n - (k + e), by omega⟩
  set a := rX (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (u 𝔓 j' j) with ha
  set b := rX (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (u 𝔓 j i) with hb
  set τ := tensorPowSection (rM H (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (σU 𝔓 j')) (k + e + d)
    with hτ
  set μ := rM L (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (m' j) with hμ
  set μ' := rM L (inf_le_right : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j') (m' j') with hμ'
  have hd : disc 𝔓 L k m' j j' = a ^ k • μ - μ' := by
    simp only [disc, functionRestrict_pow, ha, hμ, hμ']
  have hsub : k + e + d - k = e + d := by omega
  have lhs : rM (L ⊗ H.tensorPow (k + e + d)) inf_le_left (tloc 𝔓 L i k m' (k + e + d) j) =
      (b ^ (e + d) * a ^ (k + e + d)) • tensorSections μ τ := by
    rw [tloc, rM_smul, functionRestrict_pow, moduleRestrict_tensorSections, moduleRestrict_tensorPowSection, σU_overlap,
      tensorPowSection_smul', tensorSections_smul_right, smul_smul, hsub]
  have rhs : rM (L ⊗ H.tensorPow (k + e + d)) inf_le_right (tloc 𝔓 L i k m' (k + e + d) j') =
      (b ^ (e + d) * a ^ (e + d)) • tensorSections μ' τ := by
    rw [tloc, rM_smul, functionRestrict_pow, moduleRestrict_tensorSections, moduleRestrict_tensorPowSection, ← cocycle, hsub, mul_pow]
    congr 1
    exact mul_comm _ _
  rw [lhs, rhs]
  have hμ2 : a ^ k • μ = disc 𝔓 L k m' j j' + μ' := by rw [hd, sub_add_cancel]
  have hzero : (b ^ (e + d) * a ^ (e + d)) • tensorSections (disc 𝔓 L k m' j j') τ = 0 := by
    have : (b ^ (e + d) * a ^ (e + d)) • tensorSections (disc 𝔓 L k m' j j') τ =
        (b ^ d * a ^ (e + d)) • tensorSections (b ^ e • disc 𝔓 L k m' j j') τ := by
      rw [tensorSections_smul_left, smul_smul]
      congr 1
      ring
    rw [this, he j j', tensorSections_zero_left, smul_zero]
  calc (b ^ (e + d) * a ^ (k + e + d)) • tensorSections μ τ
      = (b ^ (e + d) * a ^ (e + d)) • tensorSections (a ^ k • μ) τ := by
        rw [tensorSections_smul_left, smul_smul]
        congr 1
        ring
    _ = (b ^ (e + d) * a ^ (e + d)) • tensorSections (disc 𝔓 L k m' j j') τ +
          (b ^ (e + d) * a ^ (e + d)) • tensorSections μ' τ := by
        rw [hμ2, tensorSections_add_left, smul_add]
    _ = (b ^ (e + d) * a ^ (e + d)) • tensorSections μ' τ := by rw [hzero, zero_add]

omit [IsAffineHom 𝔓.toProj] in

lemma glue (M : X.Modules) (t : ∀ j, Γ(M, U 𝔓 j))
    (ht : ∀ j j', rM M (inf_le_left : U 𝔓 j ⊓ U 𝔓 j' ≤ U 𝔓 j) (t j) = rM M inf_le_right (t j')) :
    ∃ s : Γ(M, ⊤), ∀ j, rM M le_top s = t j := by
  let F : TopCat.Sheaf Ab X.toTopCat := ⟨M.presheaf, Scheme.Modules.isSheaf M⟩
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun j => U 𝔓 j) ⊤ (fun j => homOfLE le_top)
    (le_of_eq (iSup_U 𝔓).symm) t (fun j j' => ht j j')
  exact ⟨s, hs⟩

include hL in

lemma ext_frame (i : Fin (N + 1)) (m : Γ(L, U 𝔓 i)) {W : X.Opens} (hW : W ≤ U 𝔓 i)
    (hm : IsFrameOn m W) :
    ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∃ t : Γ(L ⊗ H.tensorPow n, ⊤), IsFrameOn t W := by
  obtain ⟨k, m', hm'⟩ := numerators 𝔓 L hL i m
  obtain ⟨e, he⟩ := killers 𝔓 L hL i k m' m hm'
  refine ⟨k + e, fun n hn => ?_⟩
  obtain ⟨t, ht⟩ := glue 𝔓 (L ⊗ H.tensorPow n) (tloc 𝔓 L i k m' n)
    (localTwistedSection_agree_on_inf 𝔓 L i k m' e he n hn)
  refine ⟨t, isFrameOn_of_isFrameOn_restrict (le_top : U 𝔓 i ≤ ⊤) hW ?_⟩
  have h1 : u 𝔓 i i ^ (n - k) = 1 := by rw [u_self, one_pow]
  rw [ht i, tloc, h1, one_smul]
  have hmi : m' i = m := by
    apply moduleRestrict_injective_of_eq (M := L) (basicOpen_u_self 𝔓 i) (X.basicOpen_le (u 𝔓 i i))
    have h2 : u 𝔓 i i ^ k = 1 := by rw [u_self, one_pow]
    rw [hm' i, h2, functionRestrict_one, one_smul]
  rw [hmi]
  exact hm.tensorSections (((frame_σU 𝔓 i).tensorPowSection n).mono hW)

include hL in
lemma local_frame (i : Fin (N + 1)) (x : X) (hx : x ∈ U 𝔓 i) :
    ∃ (m : Γ(L, U 𝔓 i)) (W : X.Opens), x ∈ W ∧ W ≤ U 𝔓 i ∧ IsFrameOn m W := by
  obtain ⟨V, s, hxV, hs⟩ := hL.exists_isFrameOn x
  obtain ⟨r, hrV, hxr⟩ := (affU 𝔓 i).exists_basicOpen_le ⟨x, hxV⟩ hx
  obtain ⟨n, y, hy⟩ := (isLocalization_basicOpen_of_locallyTrivial L hL.exists_trivialization
    ⟨U 𝔓 i, affU 𝔓 i⟩ r).1 (rM L hrV s)
  refine ⟨y, X.basicOpen r, hxr, X.basicOpen_le r, isFrameOn_of_isFrameOn_restrict (X.basicOpen_le r) le_rfl ?_⟩
  change rM L (X.basicOpen_le r) y = rX (X.basicOpen_le r) (r ^ n) • rM L hrV s at hy
  rw [hy, functionRestrict_pow]
  exact frame_unit_smul ((hs.map (homOfLE hrV)).mono hrV) ((isUnit_res_basicOpen r).pow n)

include hL in
lemma finite_frames (i : Fin (N + 1)) :
    ∃ (ι : Type u) (T : Finset ι) (m : ι → Γ(L, U 𝔓 i)) (W : ι → X.Opens),
      (∀ l, W l ≤ U 𝔓 i ∧ IsFrameOn (m l) (W l)) ∧ ∀ x ∈ U 𝔓 i, ∃ l ∈ T, x ∈ W l := by
  choose m W hxW hWU hfr using local_frame 𝔓 L hL i
  obtain ⟨T, hT⟩ := (affU 𝔓 i).isCompact.elim_finite_subcover
    (fun p : U 𝔓 i => (W p.1 p.2 : Set X)) (fun p => (W p.1 p.2).isOpen)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩)
  refine ⟨U 𝔓 i, T, fun p => m p.1 p.2, fun p => W p.1 p.2, fun p => ⟨hWU p.1 p.2, hfr p.1 p.2⟩,
    fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 (hT hx)
  obtain ⟨hpT, hxp⟩ := Set.mem_iUnion.1 hp
  exact ⟨p, hpT, hxp⟩

end Ext

section NonVanish

def homOfSection (M : X.Modules) (t : Γ(M, ⊤)) : 𝟙_ X.Modules ⟶ M :=
  M.unitHomEquiv.symm (PresheafOfModules.sectionsMk (M := M.val)
    (fun V => rM M (le_top : V.unop ≤ ⊤) t)
    (by
      intro V V' i
      change (M.presheaf.map _ ≫ M.presheaf.map i) t = _
      rw [← M.presheaf.map_comp]
      rfl))

lemma homOfSection_app (M : X.Modules) (t : Γ(M, ⊤)) :
    (homOfSection M t).app ⊤ (unitSection ⊤) = t := by
  have h1 : (M.unitHomEquiv (homOfSection M t)).val (op ⊤) = rM M le_top t := by
    rw [homOfSection, Equiv.apply_symm_apply]
    rfl
  have h2 : (homOfSection M t).app ⊤ (unitSection ⊤) = (M.unitHomEquiv (homOfSection M t)).val (op ⊤) :=
    rfl
  rw [h2, h1, moduleRes_refl]

lemma not_bijective_smul_zero {Y : Scheme.{u}} [Nontrivial Γ(Y, ⊤)] {N' : Y.Modules} {r : Γ(N', ⊤)}
    (hr : r = 0) : ¬ Function.Bijective (fun g : Γ(Y, ⊤) => g • r) := by
  subst hr
  intro hb
  exact zero_ne_one (hb.1 (a₁ := 0) (a₂ := 1) (by simp only [smul_zero]))

scoped instance nontrivial_sections_spec_field (K : Type u) [Field K] : Nontrivial Γ(Spec (.of K), ⊤) :=
  (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial

lemma notMem_support_of_frame {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) (t : Γ(M, ⊤))
    {W : X.Opens} {x : X} (hx : x ∈ W) (ht : IsFrameOn t W) :
    ∃ s : 𝟙_ X.Modules ⟶ M, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  refine ⟨homOfSection M t, fun hmem => ?_⟩
  have hz : (X.fromSpecResidueField x).base
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField (X.presheaf.stalk x))) = x :=
    X.fromSpecResidueField_apply x _
  have h0 : Scheme.Modules.pullbackSection (X.fromSpecResidueField x) (homOfSection M t) = 0 :=
    (Scheme.Modules.IsInvertible.pullbackSection_eq_zero_iff_mem_support hM (homOfSection M t)
      (X.fromSpecResidueField x)).2 (by convert hmem using 2)
  have e0 : (Scheme.Modules.pullback (X.fromSpecResidueField x)).map (homOfSection M t) =
      (Scheme.Modules.pullbackUnitIso (X.fromSpecResidueField x)).hom ≫
        Scheme.Modules.pullbackSection (X.fromSpecResidueField x) (homOfSection M t) := by
    rw [Scheme.Modules.pullbackSection_def]
    exact (Iso.hom_inv_id_assoc _ _).symm
  have nat := (Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.naturality
    (homOfSection M t)
  have h3 : ((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app M).app ⊤
      t = 0 := by
    have := congrArg (fun φ => φ.app ⊤ (unitSection ⊤)) nat
    have e1 : (fun φ => φ.app ⊤ (unitSection ⊤)) ((𝟭 X.Modules).map (homOfSection M t) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app M) =
        ((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app M).app ⊤ t := by
      show ((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app M).app ⊤
        ((homOfSection M t).app ⊤ (unitSection ⊤)) = _
      rw [homOfSection_app]
    beta_reduce at e1
    rw [e1, Functor.comp_map, e0, h0] at this
    exact this.trans rfl
  have hb := Scheme.Modules.bijective_smul_unit_app_of_bijective_smul (X.fromSpecResidueField x) M t
    (V := W) (fun W' hW' => ht le_top hW') ⊤ (fun p _ => by
      change (X.fromSpecResidueField x).base p ∈ W
      rw [Subsingleton.elim (α := PrimeSpectrum (IsLocalRing.ResidueField (X.presheaf.stalk x))) p
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField (X.presheaf.stalk x))), hz]
      exact hx)
  exact not_bijective_smul_zero (by rw [h3]; exact map_zero _) hb

end NonVanish

theorem main {R : Type u} [CommRing R] {H : X.Modules} {N : ℕ} {f : X ⟶ Spec (.of R)}
    (𝔓 : H.ProjPresentation f N) [IsAffineHom 𝔓.toProj]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : X,
      ∃ s : 𝟙_ X.Modules ⟶ L ⊗ H.tensorPow n, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  choose ι T m W hW hcov using finite_frames 𝔓 L hL
  have hth : ∀ i (l : ι i), ∃ n₁ : ℕ, ∀ n, n₁ ≤ n →
      ∃ t : Γ(L ⊗ H.tensorPow n, ⊤), IsFrameOn t (W i l) :=
    fun i l => ext_frame 𝔓 L hL i (m i l) (hW i l).1 (hW i l).2
  choose n₁ hn₁ using hth
  refine ⟨Finset.univ.sup fun i => (T i).sup (n₁ i), fun n hn x => ?_⟩
  obtain ⟨i, hxi⟩ := exists_mem_U 𝔓 x
  obtain ⟨l, hlT, hxl⟩ := hcov i x hxi
  have hle : n₁ i l ≤ n :=
    le_trans (le_trans (Finset.le_sup (f := n₁ i) hlT)
      (Finset.le_sup (f := fun i => (T i).sup (n₁ i)) (Finset.mem_univ i))) hn
  obtain ⟨t, ht⟩ := hn₁ i l n hle
  exact notMem_support_of_frame (hL.tensor ((isInvertible_H 𝔓).tensorPow n)) t hxl ht

end SerreGlobalGeneration
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow.SerreGlobalGeneration"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow.SerreGlobalGeneration"

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    {H : X.Modules} {N : ℕ} (𝔓 : H.ProjPresentation f N) [IsAffineHom 𝔓.toProj]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : X,
      ∃ s : 𝟙_ X.Modules ⟶ L ⊗ H.tensorPow n, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support :=
  SerreGlobalGeneration.main 𝔓 L hL
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free ProjSpaceCech.GradedModule.H.module
attribute [-instance] ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    {H : X.Modules} {N : ℕ} (𝔓 : H.ProjPresentation f N) [IsAffineHom 𝔓.toProj]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : X,
      ∃ s : 𝟙_ X.Modules ⟶ L ⊗ H.tensorPow n, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite"

namespace KrullDimIntersectionDrop

open Set Order Topology

variable {V : Type*} [TopologicalSpace V]

theorem eq_empty_of_topologicalKrullDim_lt_zero {B : Set V}
    (h : topologicalKrullDim B < (0 : ℕ)) : B = ∅ := by
  by_contra hne
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hne
  have : Nonempty (IrreducibleCloseds B) :=
    ⟨⟨closure {⟨b, hb⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim B := krullDim_nonneg
  exact (lt_irrefl _) (h0.trans_lt (by simpa using h))

def liftIrreducibleCloseds {B : Set V} (t : Set V) (htB : t ⊆ B) (ht : IsIrreducible t) (htc : IsClosed t) :
    IrreducibleCloseds B where
  carrier := Subtype.val ⁻¹' t
  isIrreducible' := by
    have : (Subtype.val ⁻¹' t : Set B) = range (inclusion htB) := by
      rw [range_inclusion]; rfl
    rw [this, ← image_univ]
    haveI := Subtype.irreducibleSpace ht
    exact (IrreducibleSpace.isIrreducible_univ t).image _ (continuous_inclusion htB).continuousOn
  isClosed' := htc.preimage continuous_subtype_val

theorem topologicalKrullDim_inter_lt {B Z : Set V} (S : Finset (Set V))
    (hSc : ∀ t ∈ S, IsClosed t) (hSi : ∀ t ∈ S, IsIrreducible t) (hSB : B = ⋃₀ (S : Set (Set V)))
    (hZ : IsClosed Z) (havoid : ∀ t ∈ S, ¬ t ⊆ Z) (n : ℕ)
    (hdim : topologicalKrullDim B < (n + 1 : ℕ)) :
    topologicalKrullDim ↥(B ∩ Z) < n := by
  unfold topologicalKrullDim at hdim ⊢
  rw [Order.krullDim_lt_coe_iff]
  intro l
  have hsub : B ∩ Z ⊆ B := inter_subset_left

  let f : IrreducibleCloseds ↥(B ∩ Z) → IrreducibleCloseds B :=
    IrreducibleCloseds.map (inclusion hsub) (continuous_inclusion hsub)
  have hf : StrictMono f :=
    IrreducibleCloseds.map_strictMono_of_isInducing (IsEmbedding.inclusion hsub).isInducing
  let l' : LTSeries (IrreducibleCloseds B) := l.map f hf

  set c := l.last
  have hA : IsIrreducible (Subtype.val '' (c : Set ↥(B ∩ Z))) :=
    c.isIrreducible.image _ continuous_subtype_val.continuousOn
  have hAB : Subtype.val '' (c : Set ↥(B ∩ Z)) ⊆ B ∩ Z := Subtype.coe_image_subset _ _
  obtain ⟨t, htS, hAt⟩ : ∃ t ∈ S, Subtype.val '' (c : Set ↥(B ∩ Z)) ⊆ t :=
    isIrreducible_iff_sUnion_isClosed.mp hA S hSc (hSB ▸ hAB.trans inter_subset_left)
  have htB : t ⊆ B := hSB ▸ subset_sUnion_of_mem htS
  let T : IrreducibleCloseds B := liftIrreducibleCloseds t htB (hSi t htS) (hSc t htS)
  have hle : (f c : Set B) ⊆ (T : Set B) := by
    change closure (inclusion hsub '' (c : Set ↥(B ∩ Z))) ⊆ Subtype.val ⁻¹' t
    refine closure_minimal ?_ ((hSc t htS).preimage continuous_subtype_val)
    rintro _ ⟨y, hy, rfl⟩
    exact hAt ⟨y, hy, rfl⟩
  have hlast : l'.last < T := by
    rw [LTSeries.last_map]
    refine lt_of_le_of_ne hle fun heq => havoid t htS ?_

    have hcl : (f c : Set B) ⊆ Subtype.val ⁻¹' Z := by
      change closure (inclusion hsub '' (c : Set ↥(B ∩ Z))) ⊆ Subtype.val ⁻¹' Z
      refine closure_minimal ?_ (hZ.preimage continuous_subtype_val)
      rintro _ ⟨y, _, rfl⟩
      exact y.2.2
    intro v hv
    have hvT : (⟨v, htB hv⟩ : B) ∈ (T : Set B) := hv
    rw [← heq] at hvT
    exact hcl hvT
  have hlen := LTSeries.length_le_krullDim (l'.snoc T hlast)
  simp only [RelSeries.snoc_length, LTSeries.map_length, l'] at hlen
  have h := hlen.trans_lt hdim
  have h' : l.length + 1 < n + 1 := by exact_mod_cast h
  omega

end KrullDimIntersectionDrop

namespace ZeroSchemeAvoidance

p2m_open "AlgebraicGeometry.Scheme.Modules"

section scalars

variable (X : Scheme.{u})

noncomputable def unitSec (r : Γ(X, ⊤)) : (𝟙_ X.Modules).val.sections :=
  PresheafOfModules.sectionsMk (M := (𝟙_ X.Modules).val)
    (fun W => toUnitSection W.unop (X.presheaf.map (homOfLE le_top).op r))
    (by
      intro W W' f
      change toUnitSection W'.unop (X.presheaf.map f (X.presheaf.map (homOfLE le_top).op r)) = _
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
      rfl)

@[scoped simp] theorem unitSec_val (r : Γ(X, ⊤)) (W : (X.Opens)ᵒᵖ) :
    (unitSec X r).val W = toUnitSection W.unop (X.presheaf.map (homOfLE le_top).op r) := rfl

noncomputable def unitEnd (r : Γ(X, ⊤)) : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules :=
  (SheafOfModules.unitHomEquiv (𝟙_ X.Modules)).symm (unitSec X r)

theorem unitHomEquiv_unitEnd (r : Γ(X, ⊤)) :
    SheafOfModules.unitHomEquiv (𝟙_ X.Modules) (unitEnd X r) = unitSec X r :=
  Equiv.apply_symm_apply _ _

theorem unitEnd_app_one (r : Γ(X, ⊤)) (W : X.Opens) :
    (unitEnd X r).app W (toUnitSection W 1) =
      toUnitSection W (X.presheaf.map (homOfLE le_top).op r) := by
  have h := congrArg (fun σ => σ.val (op W)) (unitHomEquiv_unitEnd X r)
  simp at h
  exact h

theorem unitEnd_app (r : Γ(X, ⊤)) (W : X.Opens) (m : Γ(𝟙_ X.Modules, W)) :
    (unitEnd X r).app W m =
      toUnitSection W (ofUnitSection W m * X.presheaf.map (homOfLE le_top).op r) := by
  have : m = ofUnitSection W m • toUnitSection W 1 := by
    apply ofUnitSection_injective; rw [ofUnitSection_smul]; simp
  conv_lhs => rw [this, Scheme.Modules.Hom.app_smul, unitEnd_app_one]
  apply ofUnitSection_injective
  rw [ofUnitSection_smul]
  simp

theorem unitEnd_add (r r' : Γ(X, ⊤)) : unitEnd X (r + r') = unitEnd X r + unitEnd X r' := by
  apply Scheme.Modules.hom_ext
  intro W
  ext m
  change (unitEnd X (r + r')).app W m = (unitEnd X r).app W m + (unitEnd X r').app W m
  rw [unitEnd_app, unitEnd_app, unitEnd_app]
  apply ofUnitSection_injective
  change _ = ofUnitSection W _ + ofUnitSection W _
  simp only [ofUnitSection_toUnitSection, map_add, mul_add]
  rfl

theorem unitEnd_mul (r r' : Γ(X, ⊤)) : unitEnd X (r * r') = unitEnd X r ≫ unitEnd X r' := by
  apply Scheme.Modules.hom_ext
  intro W
  ext m
  change (unitEnd X (r * r')).app W m = (unitEnd X r').app W ((unitEnd X r).app W m)
  rw [unitEnd_app, unitEnd_app, unitEnd_app]
  simp only [ofUnitSection_toUnitSection, map_mul, mul_assoc]

theorem unitEnd_one : unitEnd X 1 = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro W
  ext m
  change (unitEnd X 1).app W m = m
  rw [unitEnd_app]
  simp only [map_one, mul_one, toUnitSection_ofUnitSection]

theorem unitEnd_zero : unitEnd X 0 = 0 := by
  have h := unitEnd_add X 0 0
  simp only [add_zero] at h
  exact left_eq_add.mp h

noncomputable def scalar {k : Type u} [Field k] (π : X ⟶ Spec (.of k)) (a : k) :
    𝟙_ X.Modules ⟶ 𝟙_ X.Modules :=
  unitEnd X (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a))

variable {k : Type u} [Field k] (π : X ⟶ Spec (.of k))

theorem scalar_add (a b : k) : scalar X π (a + b) = scalar X π a + scalar X π b := by
  simp only [scalar, map_add, unitEnd_add]

theorem scalar_mul (a b : k) : scalar X π (a * b) = scalar X π a ≫ scalar X π b := by
  simp only [scalar, map_mul, unitEnd_mul]

theorem scalar_one : scalar X π 1 = 𝟙 _ := by
  simp only [scalar, map_one, unitEnd_one]

theorem scalar_zero : scalar X π 0 = 0 := by
  simp only [scalar, map_zero, unitEnd_zero]

end scalars

section zeroScheme

variable {X : Scheme.{u}} {M : X.Modules}

theorem restrictSection_zero (U : X.Opens) :
    restrictSection (0 : 𝟙_ X.Modules ⟶ M) U = 0 := rfl

theorem restrictSection_add (s t : 𝟙_ X.Modules ⟶ M) (U : X.Opens) :
    restrictSection (s + t) U = restrictSection s U + restrictSection t U := rfl

theorem coeff_zero (U : X.Opens) (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) :
    coeff (0 : 𝟙_ X.Modules ⟶ M) U φ = 0 := by
  unfold coeff
  rw [restrictSection_zero, map_zero]
  exact map_zero _

theorem coeff_add (s t : 𝟙_ X.Modules ⟶ M) (U : X.Opens)
    (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) :
    coeff (s + t) U φ = coeff s U φ + coeff t U φ := by
  unfold coeff
  rw [restrictSection_add, map_add]
  exact map_add _ _ _

theorem coeff_unitEnd_comp (e : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules) (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens)
    (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) :
    ∃ r : Γ(X, U), coeff (e ≫ s) U φ = r * coeff s U φ := by
  set W := U.ι ''ᵁ ⊤
  set ρ : Γ(X, W) := ofUnitSection W (e.app W (toUnitSection W 1))
  refine ⟨U.topIso.hom ((U.ι.appIso ⊤).hom ρ), ?_⟩
  have h1 : restrictSection (e ≫ s) U = ((U.ι.appIso ⊤).hom ρ) • restrictSection s U := by
    unfold restrictSection
    rw [Scheme.Modules.Hom.comp_app]
    change s.app W (e.app W (toUnitSection W 1)) =
      (U.ι.appIso ⊤).inv ((U.ι.appIso ⊤).hom ρ) • s.app W (toUnitSection W 1)
    rw [Iso.hom_inv_id_apply, ← Scheme.Modules.Hom.app_smul]
    congr 1
    apply ofUnitSection_injective
    rw [ofUnitSection_smul]
    simp [ρ]
  unfold coeff
  rw [h1, Scheme.Modules.Hom.app_smul, ofUnitSection_smul, map_mul]

theorem zeroSchemeIdeal_zero : zeroSchemeIdeal (0 : 𝟙_ X.Modules ⟶ M) = ⊥ := by
  refine le_bot_iff.mp (zeroSchemeIdeal_le fun U => ?_)
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨φ, rfl⟩
  simp [coeff_zero]

theorem mem_support_zeroSchemeIdeal_zero (x : X) :
    x ∈ (zeroSchemeIdeal (0 : 𝟙_ X.Modules ⟶ M)).support := by
  rw [zeroSchemeIdeal_zero, Scheme.IdealSheafData.support_bot]
  trivial

theorem zeroSchemeIdeal_unitEnd_comp_le (e : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (s : 𝟙_ X.Modules ⟶ M) : zeroSchemeIdeal (e ≫ s) ≤ zeroSchemeIdeal s := by
  refine le_zeroSchemeIdeal fun J hJ => zeroSchemeIdeal_le fun U => ?_
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨r, hr⟩ := coeff_unitEnd_comp e s U.1 φ
  rw [SetLike.mem_coe, hr]
  exact Ideal.mul_mem_left _ _ (hJ U (coeff_mem_coeffIdeal s U.1 φ))

theorem support_le_support_unitEnd_comp (e : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (s : 𝟙_ X.Modules ⟶ M) :
    (zeroSchemeIdeal s).support ≤ (zeroSchemeIdeal (e ≫ s)).support :=
  Scheme.IdealSheafData.support_antitone (zeroSchemeIdeal_unitEnd_comp_le e s)

theorem zeroSchemeIdeal_add_le (hM : Scheme.Modules.IsInvertible M) (s t : 𝟙_ X.Modules ⟶ M) :
    zeroSchemeIdeal (s + t) ≤ zeroSchemeIdeal s ⊔ zeroSchemeIdeal t := by
  refine zeroSchemeIdeal_le fun U => ?_
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨φ, rfl⟩
  rw [SetLike.mem_coe, coeff_add, Scheme.IdealSheafData.ideal_sup]
  exact Submodule.add_mem_sup
    ((AlgebraicGeometry.Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq
      hM s).1 U (coeff_mem_coeffIdeal s U.1 φ))
    ((AlgebraicGeometry.Scheme.Modules.IsInvertible.coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq
      hM t).1 U (coeff_mem_coeffIdeal t U.1 φ))

theorem support_inf_le_support_add (hM : Scheme.Modules.IsInvertible M)
    (s t : 𝟙_ X.Modules ⟶ M) :
    (zeroSchemeIdeal s).support ⊓ (zeroSchemeIdeal t).support ≤
      (zeroSchemeIdeal (s + t)).support := by
  rw [← Scheme.IdealSheafData.support_sup]
  exact Scheme.IdealSheafData.support_antitone (zeroSchemeIdeal_add_le hM s t)

end zeroScheme

section avoidance

variable {X : Scheme.{u}} {k : Type u} [Field k] (π : X ⟶ Spec (.of k)) {M : X.Modules}
variable {ι : Type*} [Fintype ι] (σ : ι → (𝟙_ X.Modules ⟶ M))

noncomputable def comb (c : ι → k) : 𝟙_ X.Modules ⟶ M :=
  ∑ i, scalar X π (c i) ≫ σ i

theorem comb_zero : comb π σ 0 = 0 := by
  show (∑ i, scalar X π ((0 : ι → k) i) ≫ σ i) = 0
  simp_rw [Pi.zero_apply, scalar_zero]
  exact Finset.sum_eq_zero fun i _ => Limits.zero_comp

theorem comb_add (c d : ι → k) : comb π σ (c + d) = comb π σ c + comb π σ d := by
  show (∑ i, scalar X π ((c + d) i) ≫ σ i) =
    (∑ i, scalar X π (c i) ≫ σ i) + ∑ i, scalar X π (d i) ≫ σ i
  simp_rw [Pi.add_apply, scalar_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Preadditive.add_comp _ _ _ _ _ _

theorem comb_smul (a : k) (c : ι → k) : comb π σ (a • c) = scalar X π a ≫ comb π σ c := by
  show (∑ i, scalar X π ((a • c) i) ≫ σ i) = scalar X π a ≫ ∑ i, scalar X π (c i) ≫ σ i
  simp_rw [Pi.smul_apply, smul_eq_mul, scalar_mul, Category.assoc]
  rw [Preadditive.comp_sum]

theorem comb_single [DecidableEq ι] (i : ι) : comb π σ (Pi.single i 1) = σ i := by
  unfold comb
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, scalar_one, Category.id_comp]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, scalar_zero]
    exact Limits.zero_comp
  · intro h; exact absurd (Finset.mem_univ i) h

noncomputable def vanishingAt (hM : Scheme.Modules.IsInvertible M) (x : X) : Submodule k (ι → k) where
  carrier := {c | x ∈ (zeroSchemeIdeal (comb π σ c)).support}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, comb_zero]
    exact mem_support_zeroSchemeIdeal_zero x
  add_mem' := fun {c d} hc hd => by
    simp only [Set.mem_setOf_eq, comb_add]
    exact support_inf_le_support_add hM _ _ ⟨hc, hd⟩
  smul_mem' := fun a c hc => by
    simp only [Set.mem_setOf_eq, comb_smul]
    exact support_le_support_unitEnd_comp _ _ hc

theorem mem_vanishingAt (hM : Scheme.Modules.IsInvertible M) (x : X) (c : ι → k) :
    c ∈ vanishingAt π σ hM x ↔ x ∈ (zeroSchemeIdeal (comb π σ c)).support := Iff.rfl

end avoidance

theorem exists_forall_notMem_support {X : Scheme.{u}} {k : Type u} [Field k] [Infinite k]
    (π : X ⟶ Spec (.of k)) {M : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    {ι : Type*} [Finite ι] (x : ι → X) (σ : ι → (𝟙_ X.Modules ⟶ M))
    (hσ : ∀ i, x i ∉ (zeroSchemeIdeal (σ i)).support) :
    ∃ s : 𝟙_ X.Modules ⟶ M, ∀ i, x i ∉ (zeroSchemeIdeal s).support := by
  classical
  let _ := Fintype.ofFinite ι
  have hne : ∀ i, vanishingAt π σ hM (x i) ≠ ⊤ := by
    intro i h
    apply hσ i
    have : (Pi.single i 1 : ι → k) ∈ vanishingAt π σ hM (x i) := h ▸ Submodule.mem_top
    rwa [mem_vanishingAt, comb_single] at this
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne
  exact ⟨comb π σ c, fun i h => hc i h⟩

theorem main {k : Type u} [Field k] [Infinite k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k))
    [NoetherianSpace V] (n : ℕ) :
    ∀ (N : Fin n → V.Modules) (_hN : ∀ i, Scheme.Modules.IsInvertible (N i))
      (_hbpf : ∀ (i : Fin n) (x : V), ∃ s : 𝟙_ V.Modules ⟶ N i,
        x ∉ (Scheme.Modules.zeroSchemeIdeal s).support)
      (B : Set V) (_hB : IsClosed B) (_hdim : topologicalKrullDim B < n),
      ∃ s : ∀ i : Fin n, (𝟙_ V.Modules ⟶ N i),
        B ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅ := by
  induction n with
  | zero =>
    intro N hN hbpf B hB hdim
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    rw [KrullDimIntersectionDrop.eq_empty_of_topologicalKrullDim_lt_zero hdim, Set.empty_inter]
  | succ n ih =>
    intro N hN hbpf B hB hdim

    obtain ⟨S, hSf, hSc, hSi, hSB⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hB
    lift S to Finset (Set V) using hSf

    have hpt : ∀ t : S, ∃ x : V, x ∈ (t : Set V) := fun t => (hSi t t.2).nonempty
    choose pt hpt using hpt
    choose σ hσ using fun t : S => hbpf (Fin.last n) (pt t)
    obtain ⟨sl, hsl⟩ := exists_forall_notMem_support π (hN (Fin.last n)) pt σ hσ

    set Z : Set V := ((zeroSchemeIdeal sl).support : Set V) with hZdef
    have hZ : IsClosed Z := (zeroSchemeIdeal sl).support.isClosed
    have havoid : ∀ t ∈ S, ¬ t ⊆ Z := fun t ht h => hsl ⟨t, ht⟩ (h (hpt ⟨t, ht⟩))
    have hdim' : topologicalKrullDim ↥(B ∩ Z) < n :=
      KrullDimIntersectionDrop.topologicalKrullDim_inter_lt S hSc hSi (by simpa using hSB) hZ havoid n
        (by simpa using hdim)
    obtain ⟨s', hs'⟩ := ih (fun i => N i.castSucc) (fun i => hN _) (fun i => hbpf _)
      (B ∩ Z) (hB.inter hZ) hdim'
    refine ⟨Fin.snoc (α := fun i => 𝟙_ V.Modules ⟶ N i) s' sl, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem] at hs' ⊢
    rintro x ⟨hxB, hx⟩
    rw [Set.mem_iInter] at hx
    apply hs' x
    refine ⟨⟨hxB, ?_⟩, ?_⟩
    · have h := hx (Fin.last n)
      simpa only [Fin.snoc_last] using h
    · rw [Set.mem_iInter]
      intro i
      have h := hx i.castSucc
      simpa only [Fin.snoc_castSucc] using h

end ZeroSchemeAvoidance
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt.ZeroSchemeAvoidance"

theorem solution
    {k : Type u} [Field k] [Infinite k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [NoetherianSpace V]
    {n : ℕ} (N : Fin n → V.Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hbpf : ∀ (i : Fin n) (x : V), ∃ s : 𝟙_ V.Modules ⟶ N i, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support)
    (B : Set V) (hB : IsClosed B) (hdim : topologicalKrullDim B < n) :
    ∃ s : ∀ i : Fin n, (𝟙_ V.Modules ⟶ N i),
      B ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅ :=
  ZeroSchemeAvoidance.main π n N hN hbpf B hB hdim
end S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt
    {k : Type u} [Field k] [Infinite k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [NoetherianSpace V]
    {n : ℕ} (N : Fin n → V.Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hbpf : ∀ (i : Fin n) (x : V), ∃ s : 𝟙_ V.Modules ⟶ N i, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support)
    (B : Set V) (hB : IsClosed B) (hdim : topologicalKrullDim B < n) :
    ∃ s : ∀ i : Fin n, (𝟙_ V.Modules ⟶ N i),
      B ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_coeff_eq_zero_of_not_isFinite_endKerStr_of_forall_eulerChar_tensorPow_eq
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
attribute [-instance] AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-instance] AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR
attribute [-instance] DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf
attribute [-instance] AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
attribute [-simp] AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero
attribute [-simp] AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply
attribute [-simp] TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces
attribute [-simp] AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace Polynomial AlgebraicGeometry.Polynomial"
open NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

noncomputable section

namespace NonIsogenyDegree

section Poly

theorem eval_zero_basis_smul {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℚ) (m : ℚ) (hm : m ≠ 0) (i : ι) :
    (Lagrange.basis S (fun j => v j * m) i).eval 0 = (Lagrange.basis S v i).eval 0 := by
  rw [Lagrange.basis, Lagrange.basis, eval_prod, eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rw [← sub_mul, mul_inv, mul_neg, mul_neg]
  congr 1
  field_simp

theorem eval_zero_eq_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℚ) (hv : Set.InjOn v S)
    (m : ℚ) (hm : m ≠ 0) (R : ℚ[X]) (hR : R.degree < S.card) :
    R.eval 0 = ∑ j ∈ S, R.eval (v j * m) * (Lagrange.basis S v j).eval 0 := by
  have hinj : Set.InjOn (fun j => v j * m) S := fun a ha b hb h =>
    hv ha hb (mul_right_cancel₀ hm h)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hR]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_zero_basis_smul S v m hm j]

theorem poly_eq_of_forall_succ (p q : ℚ[X]) (h : ∀ m : ℕ, p.eval ((m + 1 : ℕ) : ℚ) = q.eval ((m + 1 : ℕ) : ℚ)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℚ))) ?_
    (Set.infinite_range_of_injective fun a b hab => by exact_mod_cast Nat.succ_injective (by exact_mod_cast hab))
  rintro _ ⟨m, rfl⟩
  exact h m

end Poly

section Compare

p2m_open "AlgebraicGeometry.OModulePresheaf~ker~zero"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))

theorem isInvertible_tensorPow (L : V.Modules) (hL : Scheme.Modules.IsInvertible L) (n : ℕ) :
    Scheme.Modules.IsInvertible (L.tensorPow n) := by
  induction n with
  | zero => exact Scheme.Modules.isInvertible_unit V
  | succ n ih => exact ih.tensor hL

variable (M N : V.Modules)

abbrev cmp (U : V.Opens) : Γ(M, U) ⊗[Γ(V, U)] Γ(N, U) →ₗ[Γ(V, U)] Γ(M ⊗ N, U) :=
  TensorProduct.lift (Scheme.Modules.tensorSectionsBilin M N U)

theorem cmp_tmul (U : V.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    cmp M N U (s ⊗ₜ t) = Scheme.Modules.tensorSections s t := by
  simp [cmp]

def resTw {U U' : V.Opens} (h : U ≤ U') :
    Γ(M, U') ⊗[Γ(V, U')] Γ(N, U') →ₛₗ[(V.presheaf.map (homOfLE h).op).hom] Γ(M, U) ⊗[Γ(V, U)] Γ(N, U) :=
  (ofModules π M).tensorResₛₗ (ofModules π N) h

theorem resTw_tmul {U U' : V.Opens} (h : U ≤ U') (x : Γ(M, U')) (y : Γ(N, U')) :
    resTw π M N h (x ⊗ₜ y) = M.presheaf.map (homOfLE h).op x ⊗ₜ N.presheaf.map (homOfLE h).op y := rfl

theorem cmp_resTw {U U' : V.Opens} (h : U ≤ U') (t : Γ(M, U') ⊗[Γ(V, U')] Γ(N, U')) :
    cmp M N U (resTw π M N h t) = (M ⊗ N).presheaf.map (homOfLE h).op (cmp M N U' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    rw [resTw_tmul, cmp_tmul, cmp_tmul]
    exact (Scheme.Modules.map_homOfLE_tensorSections h x y).symm
  | add a b ha hb => simp only [map_add, ha, hb]

theorem cmp_res {U U' : V.Opens} (h : U ≤ U') (t : ((ofModules π M).twist N).obj U') :
    cmp M N U (((ofModules π M).twist N).res h t) = (M ⊗ N).presheaf.map (homOfLE h).op (cmp M N U' t) :=
  cmp_resTw π M N h t

def cmpHom : AffHom ((ofModules π M).twist N) (ofModules π (M ⊗ N)) where
  app U :=
    { toFun := cmp M N U.1
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r t => map_smul (cmp M N U.1)
        ((Scheme.TwoAffineOpenCover.algebraOfHom π U.1).algebraMap r) t }
  app_smul U a t := map_smul (cmp M N U.1) a t
  naturality h := LinearMap.ext fun t => cmp_res π M N h t

theorem cmpHom_bijective (hM : (ofModules π M).IsQuasicoherent) (hN : (ofModules π N).IsQuasicoherent)
    (U : V.affineOpens) : Function.Bijective ((cmpHom π M N).app U) :=
  Scheme.Modules.bijective_lift_tensorSectionsBilin_of_isQuasicoherent π hM hN U

theorem eulerChar_eq_of_bijective [IsSeparated π] (K : V.OrderedAffineCover) {F G : OModulePresheaf π}
    (φ : AffHom F G) (hφ : ∀ U : V.affineOpens, Function.Bijective (φ.app U)) :
    F.eulerChar K = G.eulerChar K := by
  obtain ⟨⟨e0⟩, hS⟩ := AffHom.nonempty_H0_equiv_and_HSucc_equiv_of_bijective φ hφ K
  have h : ∀ i, F.cechFinrank K i = G.cechFinrank K i := by
    intro i
    cases i with
    | zero => exact e0.finrank_eq
    | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq
  rw [eulerChar_def, eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem eulerChar_ofModules_tensor_eq [IsSeparated π] (K : V.OrderedAffineCover)
    (hM : (ofModules π M).IsQuasicoherent) (hN : (ofModules π N).IsQuasicoherent) :
    (ofModules π (M ⊗ N)).eulerChar K = ((ofModules π M).twist N).eulerChar K :=
  (eulerChar_eq_of_bijective π K (cmpHom π M N) (cmpHom_bijective π M N hM hN)).symm

variable {M N} in

theorem eulerChar_congr (K : V.OrderedAffineCover) (e : M ≅ N) :
    (ofModules π M).eulerChar K = (ofModules π N).eulerChar K := by
  obtain ⟨⟨e0⟩, hS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso π e K
  have h : ∀ i, (ofModules π M).cechFinrank K i = (ofModules π N).cechFinrank K i := by
    intro i
    cases i with
    | zero => exact e0.finrank_eq
    | succ j => obtain ⟨e⟩ := hS j; exact e.finrank_eq
  rw [eulerChar_def, eulerChar_def]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

end Compare

section Skel

variable {X Y : Scheme.{u}} (φ : X ⟶ Y)

theorem cls_tensor {C : Type*} [Category C] [MonoidalCategory C] (A B : C) :
    toSkeleton (A ⊗ B) = toSkeleton A * toSkeleton B :=
  Skeleton.toSkeleton_tensorObj A B

theorem cls_unit {C : Type*} [Category C] [MonoidalCategory C] : toSkeleton (𝟙_ C) = (1 : Skeleton C) :=
  Skeleton.one_eq.symm

theorem cls_tensorPow {Z : Scheme.{u}} (N : Z.Modules) (n : ℕ) : toSkeleton (N.tensorPow n) = toSkeleton N ^ n := by
  induction n with
  | zero => rw [Scheme.Modules.tensorPow_zero, pow_zero, cls_unit]
  | succ n ih => rw [Scheme.Modules.tensorPow_succ, cls_tensor, ih, pow_succ]

theorem cls_pullback_tensor (A B : Y.Modules) :
    toSkeleton ((Scheme.Modules.pullback φ).obj (A ⊗ B)) =
      toSkeleton ((Scheme.Modules.pullback φ).obj A) * toSkeleton ((Scheme.Modules.pullback φ).obj B) := by
  rw [← cls_tensor]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨Scheme.Modules.pullbackTensorObjIso φ A B⟩

theorem cls_pullback_tensorPow (A : Y.Modules) (n : ℕ) :
    toSkeleton ((Scheme.Modules.pullback φ).obj (A.tensorPow n)) = toSkeleton ((Scheme.Modules.pullback φ).obj A) ^ n := by
  rw [← cls_tensorPow]
  exact toSkeleton_eq_toSkeleton_iff.mpr (Scheme.Modules.nonempty_pullback_tensorPow_iso φ A n)

theorem nonempty_iso_pow_pullback_tensor (𝓛 𝓗 : Y.Modules) (n m : ℕ) :
    Nonempty (((Scheme.Modules.pullback φ).obj (𝓛 ⊗ 𝓗.tensorPow n)).tensorPow m ≅
      ((Scheme.Modules.pullback φ).obj 𝓛).tensorPow m ⊗ ((Scheme.Modules.pullback φ).obj 𝓗).tensorPow (n * m)) := by
  refine toSkeleton_eq_toSkeleton_iff.mp ?_
  rw [cls_tensorPow, cls_pullback_tensor, cls_pullback_tensorPow, cls_tensor, cls_tensorPow, cls_tensorPow, mul_pow,
    ← pow_mul]

theorem nonempty_iso_tensor_pow_zero {Z : Scheme.{u}} (𝓐 𝓑 : Z.Modules) (m : ℕ) :
    Nonempty (𝓐.tensorPow m ⊗ 𝓑.tensorPow 0 ≅ 𝓐.tensorPow m) :=
  ⟨ρ_ _⟩

theorem nonempty_iso_unit_tensor {Z : Scheme.{u}} (𝓐 : Z.Modules) : Nonempty (𝟙_ Z.Modules ⊗ 𝓐 ≅ 𝓐) :=
  ⟨λ_ _⟩

end Skel

section Geometry

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem isNoetherian [IsProper f] : IsNoetherian A := by
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem dim_lt_of_ne_univ [IrreducibleSpace A] (g : ℕ) [SmoothOfRelativeDimension g f]
    (B : Set A) (hB : IsClosed B) (hne : B ≠ Set.univ) : topologicalKrullDim B < g := by
  have h1 : topologicalKrullDim B + 1 ≤ topologicalKrullDim (Set.univ : Set A) :=
    (IrreducibleSpace.isIrreducible_univ A).topologicalKrullDim_add_one_le_of_isClosed_of_ne hB
      (Set.subset_univ B) hne
  have h2 : topologicalKrullDim (Set.univ : Set A) = topologicalKrullDim A :=
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ A).isHomeomorph
  have h3 : topologicalKrullDim A ≤ g := SmoothOfRelativeDimension.topologicalKrullDim_le f g
  have h : topologicalKrullDim B + 1 ≤ (g : WithBot ℕ∞) := (h1.trans_eq h2).trans h3
  exact ENat.WithBot.add_one_le_natCast_iff.mp h

private theorem _root_.NonIsogenyDegree.isClosed_range [IsProper f] (γ : SchemeHomOver f f) : IsClosed (Set.range γ.1.base) := by
  haveI : IsProper γ.1 := by
    have : IsProper (γ.1 ≫ f) := by rw [γ.2]; infer_instance
    exact IsProper.of_comp γ.1 f
  exact γ.1.isClosedMap.isClosed_range

p2m_export "NonIsogenyDegree" "isClosed_range"
end Geometry

section Sections

variable {X Y : Scheme.{u}} (φ : X ⟶ Y) {M : Y.Modules}

theorem support_zeroSchemeIdeal_pullbackSection (hM : Scheme.Modules.IsInvertible M) (s : 𝟙_ Y.Modules ⟶ M) :
    ((Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection φ s)).support : Set X) =
      φ.base ⁻¹' (Scheme.Modules.zeroSchemeIdeal s).support := by
  rw [← Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal φ hM s, Scheme.IdealSheafData.support_comap]
  rfl

theorem univ_inter_iInter_eq_empty (hM : Scheme.Modules.IsInvertible M) {g : ℕ} (s : Fin g → (𝟙_ Y.Modules ⟶ M))
    (hs : Set.range φ.base ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set Y) = ∅) :
    (((⊤ : Closeds X) : Set X)) ∩
      ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (Scheme.Modules.pullbackSection φ (s i))).support : Set X) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have hx' : φ.base x ∈ Set.range φ.base ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set Y) := by
    refine ⟨⟨x, rfl⟩, Set.mem_iInter.mpr fun i => ?_⟩
    have := Set.mem_iInter.mp hx.2 i
    rwa [support_zeroSchemeIdeal_pullbackSection φ hM (s i)] at this
  rw [hs] at hx'
  exact hx'

end Sections

section Main

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

p2m_open "AlgebraicGeometry.OModulePresheaf~ker~zero"

theorem locTriv_unit : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧
    Nonempty ((Scheme.Modules.pullback U.ι).obj (𝟙_ A.Modules) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
  (Scheme.Modules.isInvertible_unit A).1

theorem subsingleton_sections_of_eq_bot (W : A.Opens) (h : W = ⊥) : Subsingleton Γ(A, W) := by
  subst h
  infer_instance

omit [IsAlgClosed K] in

theorem supportedIn_top (G : OModulePresheaf f) : G.SupportedIn ⊤ := by
  intro U hU
  have hU' : (U.1 : Set A) = ∅ := by simpa [Closeds.coe_top, Set.inter_univ] using hU
  have hbot : U.1 = ⊥ := TopologicalSpace.Opens.ext (by simpa using hU')
  haveI : Subsingleton Γ(A, U.1) := subsingleton_sections_of_eq_bot U.1 hbot
  exact Module.subsingleton Γ(A, U.1) _

theorem main (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (hker : ¬ IsFinite (L.endKerStr γ))
    (p : Polynomial ℚ)
    (hp : ∀ m : ℕ, ((OModulePresheaf.ofModules f
        (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ) = p.eval (m : ℚ)) :
    p.coeff g = 0 := by
  classical
  haveI : IsProper f := hA.proper
  haveI : IsIntegral A := AbelianSchemePropertyBundle.isIntegral_of_field hA
  haveI : IsNoetherian A := isNoetherian (f := f)

  set B : Set A := Set.range γ.1.base with hBdef
  have hBcl : IsClosed B := isClosed_range γ
  have hBne : B ≠ Set.univ := by
    intro hB
    haveI : Surjective γ.1 := ⟨Set.range_eq_univ.mp hB⟩
    exact hker (RelativeGroupLaw.isFinite_endKerStr_of_surjective K f L hA γ hγ)
  have hBdim : topologicalKrullDim B < g := dim_lt_of_ne_univ (f := f) g B hBcl hBne

  obtain ⟨𝓗, h𝓗, N, 𝔓, hfin⟩ := AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections K f hA
  haveI : IsFinite 𝔓.toProj := hfin
  obtain ⟨a₀, ha₀⟩ :=
    Scheme.Modules.ProjPresentation.exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow
      f 𝔓 𝓛 h𝓛

  set 𝓜 : ℕ → A.Modules := fun n => 𝓛 ⊗ 𝓗.tensorPow n with h𝓜def
  have h𝓜inv : ∀ n, Scheme.Modules.IsInvertible (𝓜 n) := fun n => h𝓛.tensor (isInvertible_tensorPow 𝓗 h𝓗 n)
  set 𝓛' : A.Modules := (Scheme.Modules.pullback γ.1).obj 𝓛 with h𝓛'def
  set 𝓗' : A.Modules := (Scheme.Modules.pullback γ.1).obj 𝓗 with h𝓗'def
  have h𝓛' : Scheme.Modules.IsInvertible 𝓛' := h𝓛.pullback γ.1
  have h𝓗' : Scheme.Modules.IsInvertible 𝓗' := h𝓗.pullback γ.1

  have hdeg : ∀ n : ℕ, a₀ ≤ n → ∃ q : ℚ[X], q.degree < g ∧
      ∀ m : ℕ, ((ofModules f (((Scheme.Modules.pullback γ.1).obj (𝓜 n)).tensorPow m)).eulerChar 𝒦 : ℚ) =
        q.eval (m : ℚ) := by
    intro n hn

    obtain ⟨s, hs⟩ :=
      Scheme.Modules.exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt f
        (fun _ : Fin g => 𝓜 n) (fun _ => h𝓜inv n) (fun _ x => ha₀ n hn x) B hBcl hBdim

    have ht := univ_inter_iInter_eq_empty γ.1 (h𝓜inv n) s hs

    have hMn : ∀ x : A, ∃ (U : A.Opens), x ∈ U ∧ Nonempty ((Scheme.Modules.pullback U.ι).obj
        ((Scheme.Modules.pullback γ.1).obj (𝓜 n)) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
      ((h𝓜inv n).pullback γ.1).1
    have hGc : (ofModules f (𝟙_ A.Modules)).IsCoherent := isCoherent_ofModules_of_locallyTrivial f _ locTriv_unit
    have hGq : (ofModules f (𝟙_ A.Modules)).IsQuasicoherent := isQuasicoherent_ofModules_of_locallyTrivial f _ locTriv_unit
    have hGs : (ofModules f (𝟙_ A.Modules)).SupportedIn ⊤ := supportedIn_top _
    have hdimtop : topologicalKrullDim ((⊤ : Closeds A) : Set A) ≤ g :=
      (Topology.IsInducing.topologicalKrullDim_le (Topology.IsEmbedding.subtypeVal.isInducing)).trans
        (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
    obtain ⟨q, -, hq⟩ := OModulePresheaf.exists_polynomial_forall_eulerChar_twist_tensorPow_eq f 𝒦
      (ofModules f (𝟙_ A.Modules)) hGc hGq ⊤ hGs g hdimtop _ hMn
    have hqdeg : q.degree < g :=
      OModulePresheaf.degree_lt_of_forall_eulerChar_twist_tensorPow_eq_of_inter_iInter_support_zeroSchemeIdeal_eq_empty
        f 𝒦 _ hMn (fun i => Scheme.Modules.pullbackSection γ.1 (s i)) (ofModules f (𝟙_ A.Modules)) hGc hGq ⊤ hGs
        ht q hq
    refine ⟨q, hqdeg, fun m => ?_⟩

    have hNq : (ofModules f (((Scheme.Modules.pullback γ.1).obj (𝓜 n)).tensorPow m)).IsQuasicoherent :=
      isQuasicoherent_ofModules_of_locallyTrivial f _ (isInvertible_tensorPow _ ((h𝓜inv n).pullback γ.1) m).1
    rw [← hq m, ← eulerChar_ofModules_tensor_eq f (𝟙_ A.Modules) _ 𝒦 hGq hNq]
    exact_mod_cast eulerChar_congr f 𝒦 (λ_ _).symm
  choose! qn hqn_deg hqn using hdeg

  have hR : ∀ m : ℕ, ∃ R : ℚ[X], R.natDegree ≤ g ∧
      ∀ n : ℕ, ((ofModules f (𝓛'.tensorPow m ⊗ 𝓗'.tensorPow n)).eulerChar 𝒦 : ℚ) = R.eval (n : ℚ) := by
    intro m
    have hMm := (isInvertible_tensorPow 𝓛' h𝓛' m).1
    exact OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq f 𝒦 (𝓛'.tensorPow m)
      (isCoherent_ofModules_of_locallyTrivial f _ hMm) (isQuasicoherent_ofModules_of_locallyTrivial f _ hMm)
      ⊤ (supportedIn_top _) g
      ((Topology.IsInducing.topologicalKrullDim_le (Topology.IsEmbedding.subtypeVal.isInducing)).trans
        (SmoothOfRelativeDimension.topologicalKrullDim_le f g))
      𝓗' h𝓗'.1
  choose R hRdeg hRval using hR

  set v : Fin (g + 1) → ℚ := fun j => ((a₀ + j : ℕ) : ℚ) with hvdef
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (g + 1))) := by
    intro a _ b _ hab
    have hab' : ((a₀ + a : ℕ) : ℚ) = ((a₀ + b : ℕ) : ℚ) := hab
    have : (a₀ + a : ℕ) = a₀ + b := by exact_mod_cast hab'
    exact Fin.ext (by omega)
  set lam : Fin (g + 1) → ℚ := fun j => (Lagrange.basis Finset.univ v j).eval 0 with hlamdef

  set P : ℚ[X] := ∑ j : Fin (g + 1), C (lam j) * qn (a₀ + j) with hPdef
  have hPdeg : P.degree < g := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe g)).mpr fun j _ => ?_)
    exact (degree_mul_le _ _).trans_lt (lt_of_le_of_lt (add_le_of_nonpos_left degree_C_le)
      (hqn_deg (a₀ + j) (Nat.le_add_right _ _)))

  have hpP : p = P := by
    refine poly_eq_of_forall_succ p P fun m₀ => ?_
    set m : ℕ := m₀ + 1 with hmdef
    have hm : (m : ℚ) ≠ 0 := by positivity

    have h0 : p.eval (m : ℚ) = (R m).eval 0 := by
      rw [← hp m]
      have := hRval m 0
      rw [Nat.cast_zero] at this
      rw [← this]
      have e1 : Nonempty (𝓛'.tensorPow m ⊗ 𝓗'.tensorPow 0 ≅ 𝓛'.tensorPow m) := nonempty_iso_tensor_pow_zero _ _ m
      obtain ⟨e1⟩ := e1
      exact_mod_cast (eulerChar_congr f 𝒦 e1).symm

    have hnode : ∀ j : Fin (g + 1), (R m).eval (v j * m) = (qn (a₀ + j)).eval (m : ℚ) := by
      intro j
      have h1 := hRval m ((a₀ + j) * m)
      have h2 := hqn (a₀ + j) (Nat.le_add_right _ _) m
      have hcast : (((a₀ + j) * m : ℕ) : ℚ) = v j * m := by rw [hvdef]; push_cast; ring
      rw [hcast] at h1
      rw [← h1, ← h2]
      obtain ⟨e⟩ := nonempty_iso_pow_pullback_tensor γ.1 𝓛 𝓗 (a₀ + j) m
      exact_mod_cast (eulerChar_congr f 𝒦 e).symm
    have hRm : (R m).degree < (Finset.univ : Finset (Fin (g + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases hR0 : R m = 0
      · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hR0]; exact_mod_cast Nat.lt_succ_of_le (hRdeg m)
    rw [h0, eval_zero_eq_sum Finset.univ v hv (m : ℚ) hm (R m) hRm, hPdef, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnode j, eval_mul, eval_C, mul_comm]

  rw [hpP]
  exact coeff_eq_zero_of_degree_lt (by exact_mod_cast hPdeg)

end Main

end NonIsogenyDegree

end

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (hker : ¬ IsFinite (L.endKerStr γ))
    (p : Polynomial ℚ)
    (hp : ∀ m : ℕ, ((OModulePresheaf.ofModules f
        (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ) = p.eval (m : ℚ)) :
    p.coeff g = 0 :=
  NonIsogenyDegree.main L hA g 𝒦 𝓛 h𝓛 γ (fun t x y => hγ t x y) hker p hp
end S_GoodReductionJacobian_RelativeGroupLaw_coeff_eq_zero_of_not_isFinite_endKerStr_of_forall_eulerChar_tensorPow_eq
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
attribute [-instance] AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy
attribute [-instance] WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin
attribute [-instance] AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply
attribute [-simp] AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd
attribute [-simp] FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc
attribute [-simp] AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.coeff_eq_zero_of_not_isFinite_endKerStr_of_forall_eulerChar_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (hker : ¬ IsFinite (L.endKerStr γ))
    (p : Polynomial ℚ)
    (hp : ∀ m : ℕ, ((OModulePresheaf.ofModules f
        (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ) = p.eval (m : ℚ)) :
    p.coeff g = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_coeff_eq_zero_of_not_isFinite_endKerStr_of_forall_eulerChar_tensorPow_eq.solution
end
