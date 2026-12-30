import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Stalks.FractionRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.ComponentReadingTopFormBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.UniformizerPrimeInStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.FormallyEtaleOfKaehlerBijective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.StalkIndexOneExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OpenImmersions.DiscreteOfFormallySmoothStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronOrderComparison
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronIntegralTopForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronBasisTopFormGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.GenericFibreOpenImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.ComponentReadingExistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SpecialFibreMaximalPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.LocalExtensionToChart
section
namespace FermatProofs.S_NeronModelInfra_ComponentReading_isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq

set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace GenericFibreInclusionOpen

theorem away_of_isFractionRing (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {ϖ : R} (hϖ : Irreducible ϖ) : IsLocalization.Away ϖ K := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  rw [IsLocalization.Away, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 (pow_ne_zero n hϖ.ne_zero))
  · intro z
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) z
    have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hs0 hϖ
    refine ⟨⟨a * v, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    show z * algebraMap R K (ϖ ^ n) = algebraMap R K (a * v)
    rw [← hv, map_mul, map_mul, ← mul_assoc]
    exact congrArg (· * algebraMap R K (v : R)) hs
  · intro x y hxy
    exact ⟨1, by simpa using hinj hxy⟩

theorem isOpenImmersion_specGenericFibreInclusion (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsOpenImmersion (specGenericFibreInclusion R K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  haveI := away_of_isFractionRing R K hϖ
  rw [specGenericFibreInclusion_eq]
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization ϖ

theorem bot_mem_range_specGenericFibreInclusion (R K : Type u) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Set.range (specGenericFibreInclusion R K).base := by
  rw [specGenericFibreInclusion_eq]
  show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap (algebraMap R K))
  rw [PrimeSpectrum.localization_comap_range K (nonZeroDivisors R)]
  show Disjoint ((nonZeroDivisors R : Submonoid R) : Set R) ((⊥ : Ideal R) : Set R)
  rw [Set.disjoint_iff]
  rintro x ⟨hx, hx0⟩
  exact nonZeroDivisors.ne_zero hx hx0

end GenericFibreInclusionOpen

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)}
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1) :
    letI := T.algebra
    letI φ : T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩) ⟶ T.Y.presheaf.stalk T.y :=
      u.1.stalkMap ⟨T.y, hyW⟩ ≫ (W.stalkIso ⟨T.y, hyW⟩).hom
    letI : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) := φ.hom.toAlgebra
    letI : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) :=
      ((algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y))).comp φ.hom).toAlgebra
    letI : Algebra R (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) := stalkAlgebra T'.f (u.1.base ⟨T.y, hyW⟩)
    IsDomain (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) ∧
      Function.Injective φ.hom ∧
      IsScalarTower R (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) ∧
      IsFractionRing (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) := by
  classical

  letI instRO : Algebra R (T.Y.presheaf.stalk T.y) := T.algebra
  haveI : Smooth T'.f := T'.smooth
  have hDom : IsDomain (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) :=
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R T'.f _).1
  haveI := hDom
  haveI hDomO : IsDomain (T.Y.presheaf.stalk T.y) := T.isDomain
  haveI hDomW : IsDomain ((W : Scheme.{u}).presheaf.stalk (⟨T.y, hyW⟩ : (W : Scheme.{u}))) :=
    MulEquiv.isDomain (T.Y.presheaf.stalk T.y) (W.stalkIso ⟨T.y, hyW⟩).commRingCatIsoToRingEquiv.toMulEquiv

  haveI hι : IsOpenImmersion (specGenericFibreInclusion R K) :=
    GenericFibreInclusionOpen.isOpenImmersion_specGenericFibreInclusion R K

  haveI hfst : IsOpenImmersion (pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K)) := inferInstance
  let U' : (W : Scheme.{u}).Opens := (pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K)).opensRange

  haveI : IsOpenImmersion T.e.1 := T.isOpenImmersion
  haveI : IsOpenImmersion T'.e.1 := T'.isOpenImmersion
  have hr : IsOpenImmersion (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 := by
    have : IsOpenImmersion ((genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫
        pullback.fst T.f (specGenericFibreInclusion R K)) := by
      rw [genericFibreRestrict_coe_comp_fst]; infer_instance
    exact IsOpenImmersion.of_comp _ (pullback.fst T.f (specGenericFibreInclusion R K))
  have huK : IsOpenImmersion (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 := by
    have : IsOpenImmersion ((genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1) := by
      rw [hu]; infer_instance
    exact IsOpenImmersion.of_comp _ T'.e.1

  haveI hU'u : IsOpenImmersion (U'.ι ≫ u.1) := by
    have heq : U'.ι ≫ u.1 =
        (pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K)).isoOpensRange.inv ≫
          ((genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫
            pullback.fst T'.f (specGenericFibreInclusion R K)) := by
      rw [genericFibreRestrict_coe_comp_fst, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [heq]; infer_instance

  have hinjRO : Function.Injective (algebraMap R (T.Y.presheaf.stalk T.y)) := by
    letI := T.algebraK
    haveI := T.isScalarTower
    have h1 : Function.Injective (algebraMap R (FractionRing (T.Y.presheaf.stalk T.y))) := by
      rw [IsScalarTower.algebraMap_eq R K (FractionRing (T.Y.presheaf.stalk T.y))]
      exact (algebraMap K _).injective.comp (IsFractionRing.injective R K)
    rw [IsScalarTower.algebraMap_eq R (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)),
      RingHom.coe_comp] at h1
    exact h1.of_comp
  have hU' : ∃ x : (W : Scheme.{u}), x ∈ U' ∧ x ⤳ (⟨T.y, hyW⟩ : (W : Scheme.{u})) := by
    let p0 : PrimeSpectrum (T.Y.presheaf.stalk T.y) := ⟨⊥, Ideal.isPrime_bot⟩
    let η : T.Y := (T.Y.fromSpecStalk T.y).base p0
    have hηy : η ⤳ T.y := by
      have : η ∈ Set.range (T.Y.fromSpecStalk T.y).base := ⟨p0, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hηW : η ∈ W := hηy.mem_open W.2 hyW
    refine ⟨⟨η, hηW⟩, ?_, (subtype_specializes_iff _ _).2 hηy⟩

    have hrange : (⟨η, hηW⟩ : (W : Scheme.{u})) ∈
        Set.range (pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K)).base := by
      rw [Scheme.Pullback.range_fst]
      show (W.ι ≫ T.f).base ⟨η, hηW⟩ ∈ Set.range (specGenericFibreInclusion R K).base
      have hfη : (W.ι ≫ T.f).base ⟨η, hηW⟩ = T.f.base η := rfl
      rw [hfη]
      have hη' : T.f.base η = (T.Y.fromSpecStalk T.y ≫ T.f).base p0 := rfl
      rw [hη', T.halg]
      have hcomap : (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk T.y)))).base p0 =
          ⟨⊥, Ideal.isPrime_bot⟩ := by
        apply PrimeSpectrum.ext
        show Ideal.comap (algebraMap R (T.Y.presheaf.stalk T.y)) ⊥ = ⊥
        rw [Ideal.comap_bot_of_injective _ hinjRO]
      rw [hcomap]
      exact GenericFibreInclusionOpen.bot_mem_range_specGenericFibreInclusion R K
    exact hrange

  have hfracW := AlgebraicGeometry.isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict
    u.1 (⟨T.y, hyW⟩ : (W : Scheme.{u})) U' hU'

  let φ : T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩) ⟶ T.Y.presheaf.stalk T.y :=
    u.1.stalkMap ⟨T.y, hyW⟩ ≫ (W.stalkIso ⟨T.y, hyW⟩).hom
  letI instO'O : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) := φ.hom.toAlgebra
  letI instO'F : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) :=
    ((algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y))).comp φ.hom).toAlgebra
  letI instRO' : Algebra R (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) := stalkAlgebra T'.f (u.1.base ⟨T.y, hyW⟩)
  have hfrac : IsFractionRing (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) := by
    letI instW : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩))
        (FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩)) :=
      ((algebraMap ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩)
        (FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩))).comp (u.1.stalkMap ⟨T.y, hyW⟩).hom).toAlgebra
    have hW : IsFractionRing (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩))
        (FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩)) := hfracW
    let θ : ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩) ≃+* (T.Y.presheaf.stalk T.y) :=
      (W.stalkIso ⟨T.y, hyW⟩).commRingCatIsoToRingEquiv
    let Θ : FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩) ≃+* FractionRing (T.Y.presheaf.stalk T.y) :=
      IsFractionRing.ringEquivOfRingEquiv θ
    let e : FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩) ≃ₐ[T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)]
        FractionRing (T.Y.presheaf.stalk T.y) :=
      AlgEquiv.ofRingEquiv (f := Θ) (fun x => by
        show Θ (algebraMap _ (FractionRing ((W : Scheme.{u}).presheaf.stalk ⟨T.y, hyW⟩)) ((u.1.stalkMap ⟨T.y, hyW⟩).hom x)) =
          algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) (φ.hom x)
        rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        rfl)
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors _) e
  refine ⟨hDom, ?_, ?_, hfrac⟩
  ·
    have h := IsFractionRing.injective (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y))
    intro a b hab
    apply h
    show algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) (φ.hom a) =
      algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) (φ.hom b)
    exact congrArg _ hab
  ·
    have hspec : Spec.map (CommRingCat.ofHom (φ.hom.comp (stalkAlgebraMap T'.f (u.1.base ⟨T.y, hyW⟩)))) =
        Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk T.y))) := by
      rw [← T.halg]
      have h1 : CommRingCat.ofHom (φ.hom.comp (stalkAlgebraMap T'.f (u.1.base ⟨T.y, hyW⟩))) =
          CommRingCat.ofHom (stalkAlgebraMap T'.f (u.1.base ⟨T.y, hyW⟩)) ≫ φ := rfl
      rw [h1, Spec.map_comp]
      have h2 : Spec.map (CommRingCat.ofHom (stalkAlgebraMap T'.f (u.1.base ⟨T.y, hyW⟩))) =
          T'.Y.fromSpecStalk (u.1.base ⟨T.y, hyW⟩) ≫ T'.f :=
        (NeronModelInfra.fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T'.f (u.1.base ⟨T.y, hyW⟩)).symm
      rw [h2, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]
      rw [u.2]
      rw [← Scheme.SpecMap_stalkMap_fromSpecStalk_assoc W.ι, ← Scheme.Opens.stalkIso_inv,
        ← Category.assoc, ← Spec.map_comp]
      erw [(W.stalkIso ⟨T.y, hyW⟩).inv_hom_id, Spec.map_id, Category.id_comp]
    have heq : φ.hom.comp (stalkAlgebraMap T'.f (u.1.base ⟨T.y, hyW⟩)) = algebraMap R (T.Y.presheaf.stalk T.y) := by
      have := Spec.map_injective hspec
      exact congrArg CommRingCat.Hom.hom this
    exact IsScalarTower.of_algebraMap_eq fun r => ((congrArg (fun g => g r) heq).symm :)
end S_NeronModelInfra_ComponentReading_isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite open AlgebraicGeometry hiding isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict open NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.ComponentReading.isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)}
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1) :
    letI := T.algebra
    letI φ : T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩) ⟶ T.Y.presheaf.stalk T.y :=
      u.1.stalkMap ⟨T.y, hyW⟩ ≫ (W.stalkIso ⟨T.y, hyW⟩).hom
    letI : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) := φ.hom.toAlgebra
    letI : Algebra (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) :=
      ((algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y))).comp φ.hom).toAlgebra
    letI : Algebra R (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) := stalkAlgebra T'.f (u.1.base ⟨T.y, hyW⟩)
    IsDomain (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) ∧
      Function.Injective φ.hom ∧
      IsScalarTower R (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (T.Y.presheaf.stalk T.y) ∧
      IsFractionRing (T'.Y.presheaf.stalk (u.1.base ⟨T.y, hyW⟩)) (FractionRing (T.Y.presheaf.stalk T.y)) := by p2m_exact_reverting @_root_.FermatProofs.S_NeronModelInfra_ComponentReading_isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq.solution
end
section
namespace FermatProofs.S_NeronModelInfra_ComponentReading_n_le_n_and_isOpenImmersion_of_n_eq_of_specializes
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace FS

theorem formallySmooth_stalk_of_smooth
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] (y : Y)
    [Algebra R (Y.presheaf.stalk y)]
    (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    Algebra.FormallySmooth R (Y.presheaf.stalk y) := by
  classical
  let O := Y.presheaf.stalk y

  have hmor : CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)) =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ (f.base y) trivial) ≫
        f.stalkMap y := by
    apply Spec.map_injective
    rw [← halg, Spec.map_comp, ← Spec.fromSpecStalk_eq, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hc : ∀ r : R, algebraMap R O r =
      (f.stalkMap y).hom (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (f.base y) trivial).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) := by
    intro r
    exact congrArg (fun φ : CommRingCat.of R ⟶ Y.presheaf.stalk y => φ.hom r) hmor

  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let A := Γ(Spec (CommRingCat.of R), ⊤)
  let B := Γ(Y, V)
  letI algAB : Algebra A B := (f.appLE ⊤ V le_top).hom.toAlgebra
  have hsAB : (f.appLE ⊤ V le_top).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  haveI : Algebra.Smooth A B := hsAB
  letI baseAlgebraFirstSections : Algebra R A := (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toAlgebra
  letI baseAlgebraSecondSections : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Smooth R A := by
    haveI : Algebra.Smooth R R := {}
    refine Algebra.Smooth.of_equiv (A := R) ?_
    exact AlgEquiv.ofBijective (Algebra.ofId R A)
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.bijective
  haveI : Algebra.Smooth R B := Algebra.Smooth.comp R A B

  let 𝔓 := hV.primeIdealOf ⟨y, hyV⟩
  letI algBO : Algebra B O := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hyV⟩ : V)
  haveI hloc : IsLocalization.AtPrime O 𝔓.asIdeal := hV.isLocalization_stalk ⟨y, hyV⟩
  have htow : ∀ r : R, algebraMap B O (algebraMap R B r) = algebraMap R O r := by
    intro r
    rw [hc r]
    change (Y.presheaf.germ V y hyV).hom ((f.appLE ⊤ V le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
      (f.stalkMap y).hom (((Spec (CommRingCat.of R)).presheaf.germ ⊤ (f.base y) trivial).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply _ (f.stalkMap y),
      Scheme.Hom.germ_stalkMap f ⊤ y trivial, Scheme.Hom.appLE, Category.assoc]
    erw [TopCat.Presheaf.germ_res]
  haveI : IsScalarTower R B O := IsScalarTower.of_algebraMap_eq fun r => (htow r).symm

  haveI : Algebra.FormallySmooth R B := inferInstance
  haveI : Algebra.FormallySmooth B O := Algebra.FormallySmooth.of_isLocalization (Rₘ := O) 𝔓.asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp R B O

end FS

namespace Transport

theorem isDomain_and_isDiscreteValuationRing_stalk_opens
    {X : Scheme.{u}} (W : X.Opens) (x : ↥W)
    [IsDomain (X.presheaf.stalk x.1)] [IsDiscreteValuationRing (X.presheaf.stalk x.1)] :
    ∃ (_ : IsDomain ((W : Scheme.{u}).presheaf.stalk x)), IsDiscreteValuationRing ((W : Scheme.{u}).presheaf.stalk x) := by
  let r : ((W : Scheme.{u}).presheaf.stalk x) ≃+* X.presheaf.stalk x.1 := (W.stalkIso x).commRingCatIsoToRingEquiv
  haveI hD : IsDomain ((W : Scheme.{u}).presheaf.stalk x) := MulEquiv.isDomain (X.presheaf.stalk x.1) r.toMulEquiv
  refine ⟨hD, ?_⟩
  haveI : IsPrincipalIdealRing ((W : Scheme.{u}).presheaf.stalk x) :=
    IsPrincipalIdealRing.of_surjective r.symm.toRingHom r.symm.surjective
  haveI : IsLocalRing ((W : Scheme.{u}).presheaf.stalk x) :=
    IsLocalRing.of_surjective' r.symm.toRingHom r.symm.surjective
  refine ⟨?_⟩
  intro h
  have hF : IsField ((W : Scheme.{u}).presheaf.stalk x) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr h
  have hF' : IsField (X.presheaf.stalk x.1) := MulEquiv.isField hF r.symm.toMulEquiv
  exact IsDiscreteValuationRing.not_a_field' (R := X.presheaf.stalk x.1)
    (IsLocalRing.isField_iff_maximalIdeal_eq.mp hF')

theorem isFractionRing_and_formallySmooth_stalk_opens
    {X Y' : Scheme.{u}} (W : X.Opens) (v : (W : Scheme.{u}) ⟶ Y') (x : ↥W)
    [IsDomain (X.presheaf.stalk x.1)] [IsDomain ((W : Scheme.{u}).presheaf.stalk x)]
    (hfrac : letI φ := v.stalkMap x ≫ (W.stalkIso x).hom
      letI : Algebra (Y'.presheaf.stalk (v.base x)) (FractionRing (X.presheaf.stalk x.1)) :=
        ((algebraMap (X.presheaf.stalk x.1) (FractionRing (X.presheaf.stalk x.1))).comp φ.hom).toAlgebra
      IsFractionRing (Y'.presheaf.stalk (v.base x)) (FractionRing (X.presheaf.stalk x.1)))
    (hfs : letI φ := v.stalkMap x ≫ (W.stalkIso x).hom
      letI : Algebra (Y'.presheaf.stalk (v.base x)) (X.presheaf.stalk x.1) := φ.hom.toAlgebra
      Algebra.FormallySmooth (Y'.presheaf.stalk (v.base x)) (X.presheaf.stalk x.1)) :
    (letI _i1 : Algebra (Y'.presheaf.stalk (v.base x)) (FractionRing ((W : Scheme.{u}).presheaf.stalk x)) :=
        ((algebraMap ((W : Scheme.{u}).presheaf.stalk x) (FractionRing ((W : Scheme.{u}).presheaf.stalk x))).comp (v.stalkMap x).hom).toAlgebra;
      IsFractionRing (Y'.presheaf.stalk (v.base x)) (FractionRing ((W : Scheme.{u}).presheaf.stalk x))) ∧
    (letI _i2 : Algebra (Y'.presheaf.stalk (v.base x)) ((W : Scheme.{u}).presheaf.stalk x) := (v.stalkMap x).hom.toAlgebra;
      Algebra.FormallySmooth (Y'.presheaf.stalk (v.base x)) ((W : Scheme.{u}).presheaf.stalk x)) := by

  let O' := Y'.presheaf.stalk (v.base x)
  let SW := (W : Scheme.{u}).presheaf.stalk x
  let SX := X.presheaf.stalk x.1
  let r : SW ≃+* SX := (W.stalkIso x).commRingCatIsoToRingEquiv
  let ψ : O' →+* SW := (v.stalkMap x).hom
  let φ : O' →+* SX := (v.stalkMap x ≫ (W.stalkIso x).hom).hom
  have hφψ : ∀ a, φ a = r (ψ a) := fun a => rfl

  letI aX : Algebra O' SX := φ.toAlgebra
  letI aW : Algebra O' SW := ψ.toAlgebra
  letI aKX : Algebra O' (FractionRing SX) := ((algebraMap SX (FractionRing SX)).comp φ).toAlgebra
  letI aKW : Algebra O' (FractionRing SW) := ((algebraMap SW (FractionRing SW)).comp ψ).toAlgebra

  let eS : SX ≃ₐ[O'] SW := AlgEquiv.ofRingEquiv (f := r.symm) (fun a => by
    show r.symm (φ a) = ψ a
    rw [hφψ, r.symm_apply_apply])
  let eK : FractionRing SX ≃ₐ[O'] FractionRing SW :=
    AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv r.symm) (fun a => by
      show IsFractionRing.ringEquivOfRingEquiv r.symm (algebraMap SX (FractionRing SX) (φ a)) =
        algebraMap SW (FractionRing SW) (ψ a)
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, hφψ, r.symm_apply_apply])
  constructor
  · haveI : IsFractionRing O' (FractionRing SX) := hfrac
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors O') eK
  · haveI : Algebra.FormallySmooth O' SX := hfs
    exact Algebra.FormallySmooth.of_equiv eS

end Transport

namespace OrderCmp

p2m_open "NeronModelInfra.TopFormOrder"

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
  {d : ℕ} [SmoothOfRelativeDimension d gK]
  {ω : Γ(gK.topDifferentials d, ⊤)}

theorem lift_comp_genericFibreRestrict
    {Y Y' : Scheme.{u}} (fY : Y ⟶ Spec (CommRingCat.of R)) (fY' : Y' ⟶ Spec (CommRingCat.of R))
    (W : Y.Opens) (v : SchemeHomOver (W.ι ≫ fY) fY')
    {S : Scheme.{u}} (a : S ⟶ (W : Scheme.{u})) (b : S ⟶ Spec (CommRingCat.of K))
    (hab : (a ≫ v.1) ≫ fY' = b ≫ specGenericFibreInclusion R K) :
    pullback.lift (a ≫ v.1) b hab =
      pullback.lift a b (by rw [← hab, Category.assoc, v.2]) ≫ (genericFibreRestrict R K fY' (W.ι ≫ fY) v).1 := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, genericFibreRestrict_coe_comp_fst, ← Category.assoc, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.lift_snd]

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem main (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1)
    (hgen : T'.y ⤳ u.1.base ⟨T.y, hyW⟩) :
    T'.n ≤ T.n ∧
    (T.n = T'.n → u.1.base ⟨T.y, hyW⟩ = T'.y ∧
      ∃ (W' : T.Y.Opens) (hW' : W' ≤ W), T.y ∈ W' ∧ IsOpenImmersion (T.Y.homOfLE hW' ≫ u.1)) := by
  classical

  letI := T.algebra
  letI := T.algebraK
  haveI := T.isScalarTower
  letI := T.algebraU
  letI := gK.sectionsAlgebra T.U
  haveI := T.isScalarTowerU
  let O := T.Y.presheaf.stalk T.y
  let F := FractionRing O
  let x : ↥W := ⟨T.y, hyW⟩
  let y₁ : ↥T'.Y := u.1.base x
  let O' := T'.Y.presheaf.stalk y₁
  let φ : O' ⟶ O := u.1.stalkMap x ≫ (W.stalkIso x).hom
  letI algO'O : Algebra O' O := φ.hom.toAlgebra
  letI algO'F : Algebra O' F := ((algebraMap O F).comp φ.hom).toAlgebra
  letI algRO' : Algebra R O' := stalkAlgebra T'.f y₁
  have halg₁ : T'.Y.fromSpecStalk y₁ ≫ T'.f = Spec.map (CommRingCat.ofHom (algebraMap R O')) :=
    fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T'.f y₁
  have hy₁ : T'.f.base y₁ = IsLocalRing.closedPoint R := by
    change (u.1 ≫ T'.f).base x = _
    rw [u.2]
    exact T.hy

  obtain ⟨hdomO', hφinj, htowRO'O, hfracO'⟩ :=
    NeronModelInfra.ComponentReading.isDomain_and_injective_stalkMap_and_isScalarTower_and_isFractionRing_of_chart_comp_eq
      K T T' W hyW u hu
  haveI : IsDomain O' := hdomO'
  haveI : IsScalarTower R O' O := htowRO'O
  haveI : IsFractionRing O' F := hfracO'
  haveI : @IsScalarTower O' O F algO'O.toSMul Algebra.toSMul algO'F.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI instROF : @IsScalarTower R O' F Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change algebraMap R F r = algebraMap O F (φ.hom (algebraMap R O' r))
    rw [show φ.hom (algebraMap R O' r) = algebraMap R O r from (IsScalarTower.algebraMap_apply R O' O r).symm]
    exact IsScalarTower.algebraMap_apply R O F r

  obtain ⟨_, _, hlocRO, hidx⟩ :=
    NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes T.f T.y T.hy T.hmax T.halg
  haveI : IsLocalHom (algebraMap R O) := hlocRO
  obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖirr.maximalIdeal_eq

  have hx' : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, T.U) F)) ≫ T.hU.fromSpec =
      (schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T'.Y.fromSpecStalk y₁, halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O'))) T'.f))
        T'.e).1 := by
    rw [T.hx]

    let q₀ : Spec O ⟶ (W : Scheme.{u}) := Spec.map (W.stalkIso x).hom ≫ (W : Scheme.{u}).fromSpecStalk x
    have hq₀ι : q₀ ≫ W.ι = T.Y.fromSpecStalk T.y := by
      change (Spec.map (W.stalkIso x).hom ≫ (W : Scheme.{u}).fromSpecStalk x) ≫ W.ι = T.Y.fromSpecStalk x.1
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk W.ι (x := x), ← Category.assoc, ← Spec.map_comp,
        ← Scheme.Opens.stalkIso_inv]
      erw [(W.stalkIso x).inv_hom_id, Spec.map_id, Category.id_comp]
      rfl
    have hq₀u : q₀ ≫ u.1 = Spec.map φ ≫ T'.Y.fromSpecStalk y₁ := by
      change (Spec.map (W.stalkIso x).hom ≫ (W : Scheme.{u}).fromSpecStalk x) ≫ u.1 =
        Spec.map (u.1.stalkMap x ≫ (W.stalkIso x).hom) ≫ T'.Y.fromSpecStalk (u.1.base x)
      rw [Spec.map_comp, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    have hspecO'F : Spec.map (CommRingCat.ofHom (algebraMap O' F)) =
        Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ Spec.map φ := by
      rw [← Spec.map_comp]; rfl

    change ((pointGenericFibre (K := K) (K' := F) (⟨T.Y.fromSpecStalk T.y, T.halg⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O))) T.f)).1 ≫ T.e.1) =
      (pointGenericFibre (K := K) (K' := F) (⟨T'.Y.fromSpecStalk y₁, halg₁⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O'))) T'.f)).1 ≫ T'.e.1
    have hcompat : (Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ q₀) ≫ W.ι ≫ T.f =
        Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ specGenericFibreInclusion R K := by
      rw [Category.assoc, ← Category.assoc q₀, hq₀ι, T.halg, ← Spec.map_comp, specGenericFibreInclusion_eq, ← Spec.map_comp]
      congr 1
      change CommRingCat.ofHom ((algebraMap O F).comp (algebraMap R O)) = CommRingCat.ofHom ((algebraMap K F).comp (algebraMap R K))
      rw [← IsScalarTower.algebraMap_eq R O F, ← IsScalarTower.algebraMap_eq R K F]
    let pt : Spec (CommRingCat.of F) ⟶ pullback (W.ι ≫ T.f) (specGenericFibreInclusion R K) :=
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap O F)) ≫ q₀) (Spec.map (CommRingCat.ofHom (algebraMap K F)))
        (by rw [Category.assoc]; exact hcompat)
    have hT : (pointGenericFibre (K := K) (K' := F) (⟨T.Y.fromSpecStalk T.y, T.halg⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O))) T.f)).1 =
        pt ≫ (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 := by
      apply pullback.hom_ext
      · rw [pointGenericFibre_coe_comp_fst, Category.assoc, genericFibreRestrict_coe_comp_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, hq₀ι]
      · rw [pointGenericFibre_coe_comp_snd, Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.lift_snd]
    have hT' : (pointGenericFibre (K := K) (K' := F) (⟨T'.Y.fromSpecStalk y₁, halg₁⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R O'))) T'.f)).1 =
        pt ≫ (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 := by
      apply pullback.hom_ext
      · rw [pointGenericFibre_coe_comp_fst, Category.assoc, genericFibreRestrict_coe_comp_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, hq₀u, hspecO'F, Category.assoc]
      · rw [pointGenericFibre_coe_comp_snd, Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.lift_snd]
    rw [hT, hT', Category.assoc, Category.assoc, hu]

  obtain ⟨b', w, hread⟩ :=
    NeronModelInfra.ComponentReading.exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
      ϖ hϖ K hω T' y₁ hy₁ hgen halg₁ F T.U T.hU T.isScalarTowerU hx' T.ωU T.hωU

  have hO : Ideal.map (algebraMap R O) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O := hidx.map_maximalIdeal
  have hσ : (letI := gK.sectionsAlgebra T.U; topFormMap K K Γ(XK, T.U) F d T.ωU) =
      (algebraMap O' F (w : O') * algebraMap O' F (algebraMap R O' ϖ) ^ T'.n) •
        topFormMap R K O' F d (exteriorPower.ιMulti O' d b') := hread
  obtain ⟨hle, hiff⟩ :=
    NeronModelInfra.TopFormOrder.le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R K O' O F ϖ hϖ hO d b' T.b T'.n w (letI := gK.sectionsAlgebra T.U; topFormMap K K Γ(XK, T.U) F d T.ωU) hσ

  have hordT : ord R K O d F (letI := gK.sectionsAlgebra T.U; topFormMap K K Γ(XK, T.U) F d T.ωU) = T.n := by
    obtain ⟨hρne, -⟩ := NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K O F d T.b
    obtain ⟨-, hordsmul⟩ := NeronModelInfra.TopFormOrder.integralTopForms_eq_span_and_ord_smul_of_basis R K O F d T.b
    have := hordsmul T.a T.ha0 hρne
    rw [T.ha]
    exact this
  rw [hordT] at hle hiff
  refine ⟨hle, fun heq => ?_⟩
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R O' O) := hiff.mp heq

  haveI : Algebra.FormallySmooth R O := FS.formallySmooth_stalk_of_smooth T.f T.y T.halg
  haveI : Algebra.FormallyEtale O' O := Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange hbij
  have hfsO : Algebra.FormallySmooth O' O := inferInstance

  obtain ⟨hdomS, hdvrS⟩ := Transport.isDomain_and_isDiscreteValuationRing_stalk_opens W x
  haveI := hdomS
  haveI := hdvrS
  obtain ⟨hfracS, hfsS⟩ := Transport.isFractionRing_and_formallySmooth_stalk_opens W u.1 x hfracO' hfsO
  obtain ⟨hϖO'0, hϖO'prime⟩ :=
    AlgebraicGeometry.Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint ϖ hϖ T'.f y₁ hy₁ halg₁
  haveI : LocallyOfFiniteType u.1 := by
    have : LocallyOfFiniteType (u.1 ≫ T'.f) := by rw [u.2]; infer_instance
    exact HasRingHomProperty.of_comp (P := @LocallyOfFiniteType) (fun _ _ h => RingHom.FiniteType.of_comp_finiteType h) this
  haveI : IsLocallyNoetherian T'.Y := LocallyOfFiniteType.isLocallyNoetherian T'.f
  obtain ⟨V, hxV, hVopen⟩ :=
    AlgebraicGeometry.exists_isOpenImmersion_of_formallySmooth_stalk_of_isFractionRing_of_isDiscreteValuationRing
      u.1 x (algebraMap R O' ϖ) hϖO'0 hϖO'prime hfracS hfsS

  let W' : T.Y.Opens := W.ι ''ᵁ V
  have hW' : W' ≤ W := by
    rintro z ⟨z', -, rfl⟩; exact z'.2
  have hyW' : T.y ∈ W' := ⟨x, hxV, rfl⟩

  have hfac : T.Y.homOfLE hW' = (W.ι.isoImage V).inv ≫ V.ι := by
    rw [← cancel_mono W.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
  haveI : IsOpenImmersion (V.ι ≫ u.1) := hVopen
  have hopen : IsOpenImmersion (T.Y.homOfLE hW' ≫ u.1) := by
    rw [hfac, Category.assoc]; infer_instance

  let ψ := V.ι ≫ u.1
  let pt : ↥V := ⟨x, hxV⟩
  have hψpt : ψ.base pt = y₁ := rfl
  have hmemr : T'.y ∈ Set.range ψ.base :=
    hgen.mem_open ψ.isOpenEmbedding.isOpen_range ⟨pt, hψpt⟩
  obtain ⟨z, hz⟩ := hmemr
  have hzpt : z ⤳ pt := by
    rw [← ψ.isOpenEmbedding.isEmbedding.isInducing.specializes_iff, hz, hψpt]; exact hgen
  have hzT : (V.ι ≫ W.ι).base z ⤳ T.y := hzpt.map (V.ι ≫ W.ι).base.hom.continuous
  have hzsp : T.f.base ((V.ι ≫ W.ι).base z) = IsLocalRing.closedPoint R := by
    change ((V.ι ≫ W.ι) ≫ T.f).base z = _
    rw [Category.assoc, ← u.2, ← Category.assoc]
    change T'.f.base (ψ.base z) = _
    rw [hz]; exact T'.hy
  have hzeq : (V.ι ≫ W.ι).base z = (V.ι ≫ W.ι).base pt := (T.hmax _ hzT hzsp).trans rfl
  have hz' : z = pt := (V.ι ≫ W.ι).isOpenEmbedding.injective hzeq
  refine ⟨?_, W', hW', hyW', hopen⟩
  change y₁ = T'.y
  rw [← hψpt, ← hz', hz]

end OrderCmp

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1)
    (hgen : T'.y ⤳ u.1.base ⟨T.y, hyW⟩) :
    T'.n ≤ T.n ∧
    (T.n = T'.n → u.1.base ⟨T.y, hyW⟩ = T'.y ∧
      ∃ (W' : T.Y.Opens) (hW' : W' ≤ W), T.y ∈ W' ∧ IsOpenImmersion (T.Y.homOfLE hW' ≫ u.1)) :=
  OrderCmp.main K hω T T' W hyW u hu hgen
end S_NeronModelInfra_ComponentReading_n_le_n_and_isOpenImmersion_of_n_eq_of_specializes
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite GoodReductionJacobian open AlgebraicGeometry hiding exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict open NeronModelInfra hiding isIndexOneExtension_stalk_of_smooth_of_forall_specializes

universe u

theorem NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T T' : ComponentReading R K gK d ω)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) T'.f)
    (hu : (genericFibreRestrict R K T'.f (W.ι ≫ T.f) u).1 ≫ T'.e.1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1)
    (hgen : T'.y ⤳ u.1.base ⟨T.y, hyW⟩) :
    T'.n ≤ T.n ∧
    (T.n = T'.n → u.1.base ⟨T.y, hyW⟩ = T'.y ∧
      ∃ (W' : T.Y.Opens) (hW' : W' ≤ W), T.y ∈ W' ∧ IsOpenImmersion (T.Y.homOfLE hW' ≫ u.1)) := by p2m_exact_reverting @_root_.FermatProofs.S_NeronModelInfra_ComponentReading_n_le_n_and_isOpenImmersion_of_n_eq_of_specializes.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SepGlue21

variable {S Y' : Scheme.{u}} (f' : Y' ⟶ S)

noncomputable abbrev δ {P Q : Scheme.{u}} (jP : P ⟶ Y') (jQ : Q ⟶ Y') :
    pullback jP jQ ⟶ pullback (jP ≫ f') (jQ ≫ f') :=
  pullback.map jP jQ (jP ≫ f') (jQ ≫ f') (𝟙 P) (𝟙 Q) f' (Category.id_comp _).symm (Category.id_comp _).symm

theorem isClosedImmersion_δ_self {P : Scheme.{u}} (j : P ⟶ Y') [Mono j]
    [IsClosedImmersion (pullback.diagonal (j ≫ f'))] : IsClosedImmersion (δ f' j j) := by
  haveI : IsIso (pullback.diagonal j) := inferInstance
  have h : δ f' j j = inv (pullback.diagonal j) ≫ pullback.diagonal (j ≫ f') := by
    rw [IsIso.eq_inv_comp]
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, pullback.diagonal_fst_assoc,
        Category.comp_id]
    · simp only [δ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, pullback.diagonal_snd_assoc,
        Category.comp_id]
  rw [h]; infer_instance

theorem isClosedImmersion_δ_of_isPullback {A B U : Scheme.{u}} (jA : A ⟶ Y') (jB : B ⟶ Y')
    (uA : U ⟶ A) (uB : U ⟶ B) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion (pullback.lift uA uB
      (by rw [← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback (jA ≫ f') (jB ≫ f'))) :
    IsClosedImmersion (δ f' jA jB) := by
  have h1 : hsq.isoPullback.hom ≫ δ f' jA jB =
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
    · simp only [δ, Category.assoc, pullback.lift_snd, Category.comp_id, IsPullback.isoPullback_hom_snd]
  have h2 : δ f' jA jB = hsq.isoPullback.inv ≫
      pullback.lift uA uB (by rw [← Category.assoc, hsq.w, Category.assoc]) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]; infer_instance

theorem isClosedImmersion_δ_symm {A B : Scheme.{u}} (jA : A ⟶ Y') (jB : B ⟶ Y')
    [IsClosedImmersion (δ f' jA jB)] : IsClosedImmersion (δ f' jB jA) := by
  have h : δ f' jB jA = (pullbackSymmetry jB jA).hom ≫ δ f' jA jB ≫ (pullbackSymmetry (jA ≫ f') (jB ≫ f')).hom := by
    apply pullback.hom_ext
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_snd_assoc]
    · simp only [δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd, pullbackSymmetry_hom_comp_fst_assoc]
  rw [h]; infer_instance

end SepGlue21

open SepGlue21 in
theorem solution
    {S Y' A B U : Scheme.{u}} (f' : Y' ⟶ S)
    (jA : A ⟶ Y') (jB : B ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    (fA : A ⟶ S) (fB : B ⟶ S) (hA : jA ≫ f' = fA) (hB : jB ≫ f' = fB) [IsSeparated fA] [IsSeparated fB]
    (uA : U ⟶ A) (uB : U ⟶ B) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion
      (pullback.lift uA uB (by rw [← hA, ← hB, ← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback fA fB)) :
    IsSeparated f' := by
  classical
  subst hA hB

  let XU : Bool → Scheme.{u} := fun b => cond b A B
  let fU : ∀ b : Bool, XU b ⟶ Y' := fun b => match b with
    | true => jA
    | false => jB
  have hfU : ∀ b : Bool, IsOpenImmersion (fU b) := by
    intro b; cases b
    · show IsOpenImmersion jB; infer_instance
    · show IsOpenImmersion jA; infer_instance
  let 𝒰 : Y'.OpenCover := ⟨⟨Bool, XU, fU⟩, ⟨by
      simpa using show ∀ y : Y', ∃ (b : Bool) (x : XU b), (fU b).base x = y from fun y => by
        have hy : y ∈ Set.range jA.base ∪ Set.range jB.base := by rw [hcov]; trivial
        rcases hy with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨true, x, hx⟩
        · exact ⟨false, x, hx⟩, by simpa using hfU⟩⟩

  have hδ : ∀ a b : Bool, IsClosedImmersion (δ f' (𝒰.f a) (𝒰.f b)) := by
    intro a b
    cases a <;> cases b
    · show IsClosedImmersion (δ f' jB jB); exact isClosedImmersion_δ_self f' jB
    · show IsClosedImmersion (δ f' jB jA)
      haveI := isClosedImmersion_δ_of_isPullback f' jA jB uA uB hsq hΓ
      exact isClosedImmersion_δ_symm f' jA jB
    · show IsClosedImmersion (δ f' jA jB); exact isClosedImmersion_δ_of_isPullback f' jA jB uA uB hsq hΓ
    · show IsClosedImmersion (δ f' jA jA); exact isClosedImmersion_δ_self f' jA

  constructor
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 f' f')
  rintro ⟨a, b⟩
  have hP := pullback_map_diagonal_isPullback (𝒰.f a) (𝒰.f b) f'

  have e : hP.isoPullback.hom ≫ pullback.snd _ _ = δ f' (𝒰.f a) (𝒰.f b) := hP.isoPullback_hom_snd
  have h3 : IsClosedImmersion (hP.isoPullback.hom ≫ pullback.snd _ _) := by rw [e]; exact hδ a b
  exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion hP.isoPullback.hom _).mp h3
end S_AlgebraicGeometry_isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift
    {S Y' A B U : Scheme.{u}} (f' : Y' ⟶ S)
    (jA : A ⟶ Y') (jB : B ⟶ Y') [IsOpenImmersion jA] [IsOpenImmersion jB]
    (hcov : Set.range jA.base ∪ Set.range jB.base = Set.univ)
    (fA : A ⟶ S) (fB : B ⟶ S) (hA : jA ≫ f' = fA) (hB : jB ≫ f' = fB) [IsSeparated fA] [IsSeparated fB]
    (uA : U ⟶ A) (uB : U ⟶ B) (hsq : IsPullback uA uB jA jB)
    (hΓ : IsClosedImmersion
      (pullback.lift uA uB (by rw [← hA, ← hB, ← Category.assoc, hsq.w, Category.assoc]) : U ⟶ pullback fA fB)) :
    IsSeparated f' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift.solution
end
section
namespace FermatProofs.ModelOfOpenChart

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace Completion21

section Main

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (q : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.1]

noncomputable def F : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (pullback f (specGenericFibreInclusion R K))
    (fun b : Bool => bif b then Y else XK)
    (fun b => match b with
      | true => pullback.fst f (specGenericFibreInclusion R K)
      | false => q.1)

scoped instance F_map_isOpenImmersion : ∀ {i j : WidePushoutShape Bool} (a : i ⟶ j), IsOpenImmersion ((F K gK f q).map a) := by
  rintro i j ⟨⟩
  · exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  · rename_i b
    cases b
    · exact inferInstanceAs (IsOpenImmersion q.1)
    · exact inferInstanceAs (IsOpenImmersion (pullback.fst f (specGenericFibreInclusion R K)))

noncomputable def Y' : Scheme.{u} := colimit (F K gK f q)

noncomputable def j : Y ⟶ Y' K gK f q := colimit.ι (F K gK f q) (some true)
noncomputable def jX : XK ⟶ Y' K gK f q := colimit.ι (F K gK f q) (some false)
noncomputable def j0 : pullback f (specGenericFibreInclusion R K) ⟶ Y' K gK f q := colimit.ι (F K gK f q) none

scoped instance : IsOpenImmersion (j K gK f q) := inferInstanceAs (IsOpenImmersion (colimit.ι (F K gK f q) (some true)))
scoped instance : IsOpenImmersion (jX K gK f q) := inferInstanceAs (IsOpenImmersion (colimit.ι (F K gK f q) (some false)))

theorem fst_j : pullback.fst f (specGenericFibreInclusion R K) ≫ j K gK f q = j0 K gK f q :=
  colimit.w (F K gK f q) (WidePushoutShape.Hom.init true)

theorem chart_comp_incl_eq : q.1 ≫ jX K gK f q = j0 K gK f q :=
  colimit.w (F K gK f q) (WidePushoutShape.Hom.init false)

noncomputable def f' : Y' K gK f q ⟶ Spec (CommRingCat.of R) :=
  colimit.desc (F K gK f q)
    (WidePushoutShape.mkCocone
      (pullback.fst f (specGenericFibreInclusion R K) ≫ f)
      (fun b => match b with
        | true => f
        | false => gK ≫ specGenericFibreInclusion R K)
      (by
        rintro ⟨⟩
        · show q.1 ≫ gK ≫ specGenericFibreInclusion R K = pullback.fst f _ ≫ f
          rw [← Category.assoc, q.2, pullback.condition]
        · rfl))

theorem j_f' : j K gK f q ≫ f' K gK f q = f :=
  colimit.ι_desc _ _

theorem jX_comp_structure_eq_genericFibre : jX K gK f q ≫ f' K gK f q = gK ≫ specGenericFibreInclusion R K :=
  colimit.ι_desc _ _

theorem cover (y : ↥(Y' K gK f q)) :
    y ∈ Set.range (j K gK f q).base ∨ y ∈ Set.range (jX K gK f q).base := by
  obtain ⟨i, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F K gK f q) y
  rcases i with _ | _ | _
  · left
    refine ⟨(pullback.fst f (specGenericFibreInclusion R K)).base x, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    rw [fst_j]; exact hx
  · right; exact ⟨x, hx⟩
  · left; exact ⟨x, hx⟩

local notation "ιK" => specGenericFibreInclusion R K

theorem j0_f' : j0 K gK f q ≫ f' K gK f q = pullback.fst f ιK ≫ f := by
  rw [← fst_j, Category.assoc, j_f']

theorem closedPoint_not_mem_range : IsLocalRing.closedPoint R ∉ Set.range (specGenericFibreInclusion R K).base := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [range_specGenericFibreInclusion_eq_basicOpen R K hϖ]
  intro h
  have h' : ϖ ∉ (IsLocalRing.closedPoint R).asIdeal := (PrimeSpectrum.mem_basicOpen ϖ _).mp h
  exact h' ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)

theorem lft [LocallyOfFiniteType gK] [LocallyOfFiniteType f] : LocallyOfFiniteType (f' K gK f q) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (F K gK f q))).mpr
  rintro (_ | _ | _)
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFiniteType (j0 K gK f q ≫ f' K gK f q)
    rw [j0_f']; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFiniteType (jX K gK f q ≫ f' K gK f q)
    rw [jX_comp_structure_eq_genericFibre]; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change LocallyOfFiniteType (j K gK f q ≫ f' K gK f q)
    rw [j_f']; infer_instance

theorem smooth (hgK : Smooth gK) (hf : Smooth f) : Smooth (f' K gK f q) := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
    (Scheme.IsLocallyDirected.openCover (F K gK f q))).mpr
  rintro (_ | _ | _)
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change Smooth (j0 K gK f q ≫ f' K gK f q)
    rw [j0_f']; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change Smooth (jX K gK f q ≫ f' K gK f q)
    rw [jX_comp_structure_eq_genericFibre]; infer_instance
  · rw [Scheme.IsLocallyDirected.openCover_f]
    change Smooth (j K gK f q ≫ f' K gK f q)
    rw [j_f']; infer_instance

theorem qc [QuasiCompact gK] [QuasiCompact f] : QuasiCompact (f' K gK f q) := by
  haveI : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace f
  haveI : CompactSpace ↥XK := QuasiCompact.compactSpace_of_compactSpace gK
  haveI : CompactSpace ↥(Y' K gK f q) := by
    constructor
    have h : Set.range (j K gK f q).base ∪ Set.range (jX K gK f q).base = Set.univ :=
      Set.eq_univ_of_forall fun y => cover K gK f q y
    rw [← h]
    exact (isCompact_range (j K gK f q).base.hom.continuous).union
      (isCompact_range (jX K gK f q).base.hom.continuous)
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr ‹_›

theorem special (y : ↥(Y' K gK f q)) (hy : (f' K gK f q).base y = IsLocalRing.closedPoint R) :
    y ∈ Set.range (j K gK f q).base := by
  rcases cover K gK f q y with h | ⟨x, hx⟩
  · exact h
  · exfalso
    apply closedPoint_not_mem_range (R := R) K
    refine ⟨gK.base x, ?_⟩
    rw [← hy, ← hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, jX_comp_structure_eq_genericFibre]

noncomputable def eInv : XK ⟶ pullback (f' K gK f q) ιK :=
  pullback.lift (jX K gK f q) gK (jX_comp_structure_eq_genericFibre K gK f q)

theorem eInv_fst : eInv K gK f q ≫ pullback.fst (f' K gK f q) ιK = jX K gK f q := pullback.lift_fst _ _ _
theorem eInv_snd : eInv K gK f q ≫ pullback.snd (f' K gK f q) ιK = gK := pullback.lift_snd _ _ _

scoped instance : IsOpenImmersion (eInv K gK f q) := by
  have : IsOpenImmersion (eInv K gK f q ≫ pullback.fst (f' K gK f q) ιK) := by
    rw [eInv_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst (f' K gK f q) ιK)

theorem eInv_surjective : Function.Surjective (eInv K gK f q).base := by
  intro z

  have key : ∀ x : ↥XK, (jX K gK f q).base x = (pullback.fst (f' K gK f q) ιK).base z →
      ∃ x' : ↥XK, (eInv K gK f q).base x' = z := by
    intro x hx
    refine ⟨x, (pullback.fst (f' K gK f q) ιK).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, eInv_fst]
    exact hx
  rcases cover K gK f q ((pullback.fst (f' K gK f q) ιK).base z) with ⟨y, hy⟩ | ⟨x, hx⟩
  ·
    have hyK : y ∈ Set.range (pullback.fst f ιK).base := by
      rw [Scheme.Pullback.range_fst]
      refine ⟨(pullback.snd (f' K gK f q) ιK).base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, ← hy,
        ← Scheme.Hom.comp_apply, j_f']
    obtain ⟨w, rfl⟩ := hyK
    apply key (q.1.base w)
    rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, chart_comp_incl_eq, fst_j]
  · exact key x hx

scoped instance : IsIso (eInv K gK f q) :=
  (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨eInv_surjective K gK f q⟩⟩

noncomputable def e : SchemeHomOver (pullback.snd (f' K gK f q) ιK) gK :=
  ⟨inv (eInv K gK f q), by rw [IsIso.inv_comp_eq, eInv_snd]⟩

scoped instance : IsIso (e K gK f q).1 := inferInstanceAs (IsIso (inv (eInv K gK f q)))

theorem comp_e :
    schemeHomOverComp (genericFibreRestrict R K (f' K gK f q) f ⟨j K gK f q, j_f' K gK f q⟩) (e K gK f q) = q := by
  apply Subtype.ext
  rw [schemeHomOverComp_coe]
  change (genericFibreRestrict R K (f' K gK f q) f ⟨j K gK f q, j_f' K gK f q⟩).1 ≫ inv (eInv K gK f q) = q.1
  rw [IsIso.comp_inv_eq]
  apply pullback.hom_ext
  · rw [Category.assoc, eInv_fst, chart_comp_incl_eq, ← fst_j]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, eInv_snd, q.2]
    exact pullback.lift_snd _ _ _

theorem isPullback : IsPullback (pullback.fst f ιK) q.1 (j K gK f q) (jX K gK f q) := by
  have hw : pullback.fst f ιK ≫ j K gK f q = q.1 ≫ jX K gK f q := by rw [fst_j, chart_comp_incl_eq]
  let s : pullback f ιK ⟶ pullback (j K gK f q) (jX K gK f q) := pullback.lift (pullback.fst f ιK) q.1 hw
  have hr : pullback.fst (j K gK f q) (jX K gK f q) ≫ f =
      (pullback.snd (j K gK f q) (jX K gK f q) ≫ gK) ≫ ιK := by
    rw [Category.assoc, ← jX_comp_structure_eq_genericFibre K gK f q, ← Category.assoc, ← pullback.condition, Category.assoc, j_f']
  let r : pullback (j K gK f q) (jX K gK f q) ⟶ pullback f ιK :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ gK) hr
  have hrq : r ≫ q.1 = pullback.snd (j K gK f q) (jX K gK f q) := by
    rw [← cancel_mono (jX K gK f q), Category.assoc, chart_comp_incl_eq, ← fst_j, ← Category.assoc, pullback.lift_fst,
      pullback.condition]
  have hsr : s ≫ r = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.id_comp, q.2]
  have hrs : r ≫ s = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, hrq]
  haveI : IsIso s := ⟨⟨r, hsr, hrs⟩⟩
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso s) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem graph_isClosedImmersion [IsSeparated gK] (w : pullback.fst f ιK ≫ f = q.1 ≫ gK ≫ ιK) :
    IsClosedImmersion (pullback.lift (pullback.fst f ιK) q.1 w : pullback f ιK ⟶ pullback f (gK ≫ ιK)) := by
  let Γ : pullback f ιK ⟶ pullback (q.1 ≫ gK) gK := pullback.lift (𝟙 _) q.1 (Category.id_comp _)
  have hΓ : IsClosedImmersion Γ := inferInstance
  let c : pullback (q.1 ≫ gK) gK ≅ pullback (pullback.snd f ιK) gK := pullback.congrHom q.2 rfl
  let G : pullback (pullback.snd f ιK) gK ≅ pullback f (gK ≫ ιK) := pullbackLeftPullbackSndIso f ιK gK
  have heq : pullback.lift (pullback.fst f ιK) q.1 w = Γ ≫ c.hom ≫ G.hom := by
    apply pullback.hom_ext
    · simp only [Γ, c, G, Category.assoc, pullback.lift_fst, pullbackLeftPullbackSndIso_hom_fst,
        pullback.congrHom_hom, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
    · simp only [Γ, c, G, Category.assoc, pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd,
        pullback.congrHom_hom, Category.comp_id]
  rw [heq]
  infer_instance

theorem sep [IsSeparated gK] [IsSeparated f] : IsSeparated (f' K gK f q) :=
  AlgebraicGeometry.isSeparated_of_isOpenImmersion_of_isPullback_of_isClosedImmersion_lift
    (f' K gK f q) (j K gK f q) (jX K gK f q) (Set.eq_univ_of_forall fun y => cover K gK f q y)
    f (gK ≫ ιK) (j_f' K gK f q) (jX_comp_structure_eq_genericFibre K gK f q)
    (pullback.fst f ιK) q.1 (isPullback K gK f q) (graph_isClosedImmersion K gK f q _)

end Main

end Completion21
p2m_reactivate "FermatProofs.ModelOfOpenChart.Completion21"

open Completion21 in

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (q : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.1] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ Y') (hj : j ≫ f' = f)
      (e : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K)) gK),
      IsOpenImmersion j ∧ IsSeparated f' ∧ LocallyOfFiniteType f' ∧ QuasiCompact f' ∧ IsIso e.1 ∧
      (∀ y' : Y', f'.base y' = IsLocalRing.closedPoint R → y' ∈ Set.range j.base) ∧
      schemeHomOverComp (genericFibreRestrict R K f' f ⟨j, hj⟩) e = q ∧
      (Smooth gK → Smooth f → Smooth f') := by
  refine ⟨Y' K gK f q, f' K gK f q, j K gK f q, j_f' K gK f q, e K gK f q, inferInstance, sep K gK f q,
    lft K gK f q, qc K gK f q, inferInstance, special K gK f q, comp_e K gK f q, fun h₁ h₂ => smooth K gK f q h₁ h₂⟩
end ModelOfOpenChart
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

theorem NeronModelInfra.exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (q : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion q.1] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (CommRingCat.of R)) (j : Y ⟶ Y') (hj : j ≫ f' = f)
      (e : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K)) gK),
      IsOpenImmersion j ∧ IsSeparated f' ∧ LocallyOfFiniteType f' ∧ QuasiCompact f' ∧ IsIso e.1 ∧
      (∀ y' : Y', f'.base y' = IsLocalRing.closedPoint R → y' ∈ Set.range j.base) ∧
      schemeHomOverComp (genericFibreRestrict R K f' f ⟨j, hj⟩) e = q ∧
      (Smooth gK → Smooth f → Smooth f') := by p2m_exact_reverting @_root_.FermatProofs.ModelOfOpenChart.solution
end
section
namespace FermatProofs.MinimalComponentExistence
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian TopologicalSpace Topology

universe u

noncomputable section

namespace MinimalComponentAssembly

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
  [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]

local notation "ιK" => specGenericFibreInclusion R K

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth gK] [IsSeparated gK]
  [LocallyOfFiniteType gK] [QuasiCompact gK] in
theorem genericFibreRestrict_incl_val {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (W : Y.Opens) :
    (genericFibreRestrict R K f (W.ι ≫ f) ⟨W.ι, rfl⟩).1 =
      pullback.map (W.ι ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) W.ι (𝟙 _)
        (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  apply pullback.hom_ext
  · simp only [genericFibreRestrict, pullback.map, pullback.lift_fst, Category.comp_id]
  · simp only [genericFibreRestrict, pullback.map, pullback.lift_snd, Category.comp_id]

structure Completion (M : ModelFamily R K gK) (i : M.ι) where
  Y' : Scheme.{u}
  f' : Y' ⟶ Spec (CommRingCat.of R)
  j : M.X i ⟶ Y'
  hj : j ≫ f' = M.str i
  e' : SchemeHomOver (pullback.snd f' (specGenericFibreInclusion R K)) gK
  hjo : IsOpenImmersion j
  sep : IsSeparated f'
  lft : LocallyOfFiniteType f'
  qc : QuasiCompact f'
  iso : IsIso e'.1
  hsurj : ∀ y' : Y', f'.base y' = IsLocalRing.closedPoint R → y' ∈ Set.range j.base
  comp_eq_chart : schemeHomOverComp (genericFibreRestrict R K f' (M.str i) ⟨j, hj⟩) e' = M.chart i
  smooth : Smooth f'

theorem nonempty_completion (M : ModelFamily R K gK)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i)) (i : M.ι) : Nonempty (Completion K M i) := by
  haveI := (hM i).1; haveI := (hM i).2.1; haveI := (hM i).2.2.1; haveI := (hM i).2.2.2
  obtain ⟨Y', f', j, hj, e', hjo, hsep, hlft, hqc, hiso, hsurj, comp_eq_chart, hsm⟩ :=
    NeronModelInfra.exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart K gK (M.str i)
      (M.chart i)
  exact ⟨⟨Y', f', j, hj, e', hjo, hsep, hlft, hqc, hiso, hsurj, comp_eq_chart, hsm ‹_› ‹_›⟩⟩

section Main

variable (M : ModelFamily R K gK) (hfin : Finite M.ι)
  (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
    QuasiCompact (M.str i))

def Cpl (i : M.ι) : Completion K M i := (nonempty_completion K M hM i).some

scoped instance (i : M.ι) : Smooth (Cpl K M hM i).f' := (Cpl K M hM i).smooth
scoped instance (i : M.ι) : IsSeparated (Cpl K M hM i).f' := (Cpl K M hM i).sep
scoped instance (i : M.ι) : LocallyOfFiniteType (Cpl K M hM i).f' := (Cpl K M hM i).lft
scoped instance (i : M.ι) : QuasiCompact (Cpl K M hM i).f' := (Cpl K M hM i).qc
scoped instance (i : M.ι) : IsOpenImmersion (Cpl K M hM i).j := (Cpl K M hM i).hjo
scoped instance (i : M.ι) : IsIso (Cpl K M hM i).e'.1 := (Cpl K M hM i).iso

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth gK] [IsSeparated gK]
  [LocallyOfFiniteType gK] [QuasiCompact gK] in
theorem noetherianSpace_of {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [IsNoetherianRing R]
    [LocallyOfFiniteType f] [QuasiCompact f] : NoetherianSpace Y := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian Y := {}
  infer_instance

def IsMaxSpecial {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (ξ : Y) : Prop :=
  f.base ξ = IsLocalRing.closedPoint R ∧
    ∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ

def Idx : Type u := Σ i : M.ι, {ξ : ↥(Cpl K M hM i).Y' // IsMaxSpecial (Cpl K M hM i).f' ξ}

include hfin in
theorem finite_idx : Finite (Idx K M hM) := by
  haveI := hfin
  haveI : ∀ i : M.ι, Finite {ξ : ↥(Cpl K M hM i).Y' // IsMaxSpecial (Cpl K M hM i).f' ξ} := fun i =>
    (NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
      (Cpl K M hM i).f').1.to_subtype
  exact Finite.instSigma

variable {d : ℕ} [SmoothOfRelativeDimension d gK] {ω : Γ(gK.topDifferentials d, ⊤)}
  (hω : Scheme.Modules.IsFrameOn ω ⊤)

structure RTail {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) (y : Y) where
  isDomain : IsDomain (Y.presheaf.stalk y)
  isDiscreteValuationRing : IsDiscreteValuationRing (Y.presheaf.stalk y)
  algebra : Algebra R (Y.presheaf.stalk y)
  halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))
  algebraK : Algebra K (FractionRing (Y.presheaf.stalk y))
  isScalarTower : IsScalarTower R K (FractionRing (Y.presheaf.stalk y))
  b : Module.Basis (Fin d) (Y.presheaf.stalk y) (Ω[Y.presheaf.stalk y⁄R])
  U : XK.Opens
  hU : IsAffineOpen U
  algebraU : Algebra Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  isScalarTowerU : letI := gK.sectionsAlgebra U
    IsScalarTower K Γ(XK, U) (FractionRing (Y.presheaf.stalk y))
  hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) (FractionRing (Y.presheaf.stalk y)))) ≫ hU.fromSpec =
    (schemeHomOverComp
      (pointGenericFibre (K := K) (K' := FractionRing (Y.presheaf.stalk y))
        (⟨Y.fromSpecStalk y, halg⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) f))
      e).1
  ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U))
  hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω
  a : FractionRing (Y.presheaf.stalk y)
  ha : letI := gK.sectionsAlgebra U
    TopFormOrder.topFormMap K K Γ(XK, U) (FractionRing (Y.presheaf.stalk y)) d ωU =
      a • TopFormOrder.topFormMap R K (Y.presheaf.stalk y) (FractionRing (Y.presheaf.stalk y)) d
        (exteriorPower.ιMulti (Y.presheaf.stalk y) d b)
  ha0 : a ≠ 0

include hω in
omit [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK] [Smooth gK] in
theorem nonempty_rtail {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    Nonempty (RTail K (gK := gK) (d := d) (ω := ω) f e y) := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, h16, h17⟩ :=
    NeronModelInfra.exists_componentReading_of_smooth_of_maximal_point K gK d ω hω f e y hy hmax
  exact ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, h16, h17⟩⟩

def tail {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    RTail K (gK := gK) (d := d) (ω := ω) f e y :=
  Classical.choice (nonempty_rtail K hω f e y hy hmax)

@[reducible] def componentReadingOfPoint {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [hs : Smooth f]
    [hl : LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [ho : IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    ComponentReading R K gK d ω :=
  let t := tail K hω f e y hy hmax
  { Y := Y, f := f, smooth := hs, locallyOfFiniteType := hl, e := e, isOpenImmersion := ho, y := y,
    hy := hy, hmax := hmax,
    isDomain := t.isDomain, isDiscreteValuationRing := t.isDiscreteValuationRing, algebra := t.algebra,
    halg := t.halg, algebraK := t.algebraK, isScalarTower := t.isScalarTower, b := t.b, U := t.U, hU := t.hU,
    algebraU := t.algebraU, isScalarTowerU := t.isScalarTowerU, hx := t.hx, ωU := t.ωU, hωU := t.hωU,
    a := t.a, ha := t.ha, ha0 := t.ha0 }

omit [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK] [Smooth gK] in
@[scoped simp] theorem componentReadingOfPoint_Y {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1]
    (y : Y) (hy : f.base y = IsLocalRing.closedPoint R)
    (hmax : ∀ y' : Y, y' ⤳ y → f.base y' = IsLocalRing.closedPoint R → y' = y) :
    (componentReadingOfPoint K hω f e y hy hmax).Y = Y := rfl

section Members

variable (c : Idx K M hM)

abbrev Yp : Scheme.{u} := (Cpl K M hM c.1).Y'

abbrev fp : Yp K M hM c ⟶ Spec (CommRingCat.of R) := (Cpl K M hM c.1).f'

scoped instance : NoetherianSpace ↥(Yp K M hM c) := noetherianSpace_of (fp K M hM c)

theorem exists_V : ∃ V : (Yp K M hM c).Opens, c.2.1 ∈ V ∧
    (∀ y', (fp K M hM c).base y' ≠ IsLocalRing.closedPoint R → y' ∈ V) ∧
    (∀ y', y' ∈ V → (fp K M hM c).base y' = IsLocalRing.closedPoint R → c.2.1 ⤳ y') ∧
    (∀ y', (fp K M hM c).base y' = IsLocalRing.closedPoint R → c.2.1 ⤳ y' → y' ∈ V) :=
  (NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
    (fp K M hM c)).2.2 c.2.1 c.2.2.1 c.2.2.2

def V : (Yp K M hM c).Opens := (exists_V K M hM c).choose

theorem mem_V : c.2.1 ∈ V K M hM c := (exists_V K M hM c).choose_spec.1
theorem mem_V_of_ne (y' : ↥(Yp K M hM c)) (h : (fp K M hM c).base y' ≠ IsLocalRing.closedPoint R) :
    y' ∈ V K M hM c := (exists_V K M hM c).choose_spec.2.1 y' h
theorem gen_V (y' : ↥(Yp K M hM c)) (h : y' ∈ V K M hM c)
    (h' : (fp K M hM c).base y' = IsLocalRing.closedPoint R) : c.2.1 ⤳ y' :=
  (exists_V K M hM c).choose_spec.2.2.1 y' h h'
theorem mem_V_of_specializes (y' : ↥(Yp K M hM c)) (h' : (fp K M hM c).base y' = IsLocalRing.closedPoint R)
    (h : c.2.1 ⤳ y') : y' ∈ V K M hM c :=
  (exists_V K M hM c).choose_spec.2.2.2 y' h' h

abbrev Yc : Scheme.{u} := ↑(V K M hM c)

abbrev fc : Yc K M hM c ⟶ Spec (CommRingCat.of R) := (V K M hM c).ι ≫ fp K M hM c

def ec : SchemeHomOver (pullback.snd (fc K M hM c) (specGenericFibreInclusion R K)) gK :=
  schemeHomOverComp (genericFibreRestrict R K (fp K M hM c) (fc K M hM c) ⟨(V K M hM c).ι, rfl⟩)
    (Cpl K M hM c.1).e'

def yc : ↥(Yc K M hM c) := ⟨c.2.1, mem_V K M hM c⟩

theorem incl_base_yc_eq : ((V K M hM c).ι).base (yc K M hM c) = c.2.1 := rfl

theorem fc_base (y' : ↥(Yc K M hM c)) : (fc K M hM c).base y' = (fp K M hM c).base y'.1 := rfl

theorem componentPoint_maps_to_closedPoint : (fc K M hM c).base (yc K M hM c) = IsLocalRing.closedPoint R := c.2.2.1

theorem eq_of_specializes_componentPoint (y' : ↥(Yc K M hM c)) (h : y' ⤳ yc K M hM c)
    (h' : (fc K M hM c).base y' = IsLocalRing.closedPoint R) : y' = yc K M hM c := by
  apply Subtype.ext
  have h1 : y'.1 ⤳ c.2.1 := h.map (V K M hM c).ι.continuous
  exact c.2.2.2 y'.1 h1 h'

theorem yc_specializes_of_mem_specialFibre (y' : ↥(Yc K M hM c)) (h' : (fc K M hM c).base y' = IsLocalRing.closedPoint R) :
    yc K M hM c ⤳ y' := by
  have h1 : (V K M hM c).ι.base (yc K M hM c) ⤳ (V K M hM c).ι.base y' := gen_V K M hM c y'.1 y'.2 h'
  exact ((V K M hM c).ι.isOpenEmbedding.isInducing.specializes_iff).mp h1

scoped instance : IsOpenImmersion (ec K M hM c).1 := by
  change IsOpenImmersion ((genericFibreRestrict R K (fp K M hM c) (fc K M hM c) ⟨(V K M hM c).ι, rfl⟩).1 ≫
    (Cpl K M hM c.1).e'.1)
  rw [genericFibreRestrict_incl_val]
  infer_instance

end Members

omit [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK] in

theorem specGenericFibreInclusion_base_ne (s : ↥(Spec (CommRingCat.of K))) :
    (specGenericFibreInclusion R K).base s ≠ IsLocalRing.closedPoint R := by
  intro h
  have h1 : ((specGenericFibreInclusion R K).base s).asIdeal = (IsLocalRing.closedPoint R).asIdeal := by rw [h]
  rw [specGenericFibreInclusion_eq, Spec.map_base] at h1
  change (PrimeSpectrum.comap (algebraMap R K) s).asIdeal = _ at h1
  rw [PrimeSpectrum.comap_asIdeal] at h1
  have h2 : s.asIdeal = ⊥ := by
    haveI : s.asIdeal.IsPrime := s.2
    exact (Ideal.eq_bot_of_prime s.asIdeal)
  rw [h2, Ideal.comap_bot_of_injective (algebraMap R K) (IsFractionRing.injective R K)] at h1
  exact IsDiscreteValuationRing.not_a_field R (by
    change IsLocalRing.maximalIdeal R = ⊥
    have : (IsLocalRing.closedPoint R).asIdeal = IsLocalRing.maximalIdeal R := rfl
    rw [← this, ← h1])

section Members2

variable (c : Idx K M hM)

scoped instance : IsIso (ec K M hM c).1 := by
  change IsIso ((genericFibreRestrict R K (fp K M hM c) (fc K M hM c) ⟨(V K M hM c).ι, rfl⟩).1 ≫
    (Cpl K M hM c.1).e'.1)
  rw [genericFibreRestrict_incl_val]
  haveI : IsIso (pullback.map ((V K M hM c).ι ≫ fp K M hM c) (specGenericFibreInclusion R K) (fp K M hM c)
      (specGenericFibreInclusion R K) (V K M hM c).ι (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨?_⟩⟩
    rw [← Set.range_eq_univ, Scheme.Pullback.range_map]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, iff_true]
    refine ⟨?_, ?_⟩
    · rw [Scheme.Opens.range_ι]
      apply mem_V_of_ne
      intro hp
      refine specGenericFibreInclusion_base_ne (R := R) K
        ((pullback.snd (fp K M hM c) (specGenericFibreInclusion R K)).base p) ?_
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact hp
    · exact ⟨(pullback.snd (fp K M hM c) (specGenericFibreInclusion R K)).base p, rfl⟩
  infer_instance

@[reducible] def Tc : ComponentReading R K gK d ω :=
  componentReadingOfPoint K hω (fc K M hM c) (ec K M hM c) (yc K M hM c) (componentPoint_maps_to_closedPoint K M hM c) (eq_of_specializes_componentPoint K M hM c)

theorem Tc_Y_eq_Yc : (Tc K M hM hω c).Y = Yc K M hM c := rfl
theorem Tc_f_eq_fc : (Tc K M hM hω c).f = fc K M hM c := rfl
theorem Tc_e_eq_ec : (Tc K M hM hω c).e = ec K M hM c := rfl
theorem Tc_point_eq_yc : (Tc K M hM hω c).y = yc K M hM c := rfl

end Members2

section Reach

variable (hpts : M.CatchesIndexOnePoints)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth gK] [IsSeparated gK]
  [LocallyOfFiniteType gK] [QuasiCompact gK] in

theorem genericFibreRestrict_inclusion_comp {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) (U : Y.Opens) {W' : Scheme.{u}}
    (k : W' ⟶ ↑U) :
    (genericFibreRestrict R K (U.ι ≫ f) ((k ≫ U.ι) ≫ f) ⟨k, (Category.assoc _ _ _).symm⟩).1 ≫
      pullback.map (U.ι ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
    pullback.map ((k ≫ U.ι) ≫ f) (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K) (k ≫ U.ι)
        (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  apply pullback.hom_ext
  · simp only [genericFibreRestrict, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.comp_id]
  · simp only [genericFibreRestrict, Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id]

include hpts in
theorem reach (T : ComponentReading R K gK d ω) :
    ∃ (c : Idx K M hM) (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c)),
      (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) u).1 ≫ (ec K M hM c).1 =
        (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1 ∧
      yc K M hM c ⤳ u.1.base ⟨T.y, hyW⟩ := by
  obtain ⟨i, U, hU, u₀, hc₀⟩ := NeronModelInfra.exists_nhds_extension_chart_of_catchesIndexOnePoints K M
    (fun i => (hM i).2.2.1) hpts T.f T.e T.y T.hy T.hmax
  set Cp := Cpl K M hM i
  set u₁ : (U : Scheme.{u}) ⟶ Cp.Y' := u₀.1 ≫ Cp.j with hu₁
  have hu₁f : u₁ ≫ Cp.f' = U.ι ≫ T.f := by rw [hu₁, Category.assoc, Cp.hj, u₀.2]
  set p : ↥Cp.Y' := u₁.base ⟨T.y, hU⟩ with hp
  have hps : Cp.f'.base p = IsLocalRing.closedPoint R := by
    rw [hp, ← Scheme.Hom.comp_apply, hu₁f, Scheme.Hom.comp_apply]
    exact T.hy
  obtain ⟨ξ, ⟨⟨hξs, hξmax⟩, hξp⟩, -⟩ :=
    (NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens Cp.f').2.1 p hps
  let c : Idx K M hM := ⟨i, ⟨ξ, hξs, hξmax⟩⟩
  have hpV : p ∈ V K M hM c := mem_V_of_specializes K M hM c p hps hξp
  let W₀ : (U : Scheme.{u}).Opens := u₁ ⁻¹ᵁ (V K M hM c)
  let W : T.Y.Opens := U.ι ''ᵁ W₀
  have hyW : T.y ∈ W := by
    refine ⟨⟨T.y, hU⟩, hpV, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : (W : Scheme.{u}) ⟶ ↑U, k = (U.ι.isoImage W₀).inv ≫ W₀.ι := ⟨_, rfl⟩
  have hk : k ≫ U.ι = W.ι := by rw [hkdef, Category.assoc]; exact Scheme.Hom.isoImage_inv_ι _ _
  obtain ⟨uu, huudef⟩ : ∃ uu : (W : Scheme.{u}) ⟶ Yc K M hM c, uu = (U.ι.isoImage W₀).inv ≫ (u₁ ∣_ V K M hM c) :=
    ⟨_, rfl⟩
  have huuV : uu ≫ (V K M hM c).ι = k ≫ u₁ := by
    rw [huudef, hkdef, Category.assoc, Category.assoc, morphismRestrict_ι]
  have huu : uu ≫ fc K M hM c = W.ι ≫ T.f := by
    change uu ≫ (V K M hM c).ι ≫ Cp.f' = W.ι ≫ T.f
    rw [← Category.assoc, huuV, Category.assoc, hu₁f, ← hk, Category.assoc]
  refine ⟨c, W, hyW, ⟨uu, huu⟩, ?_, ?_⟩
  ·

    let w : SchemeHomOver (W.ι ≫ T.f) (U.ι ≫ T.f) := ⟨k, by rw [← hk, Category.assoc]⟩
    have hcomp : schemeHomOverComp (⟨uu, huu⟩ : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c))
        (⟨(V K M hM c).ι, rfl⟩ : SchemeHomOver (fc K M hM c) Cp.f') =
        schemeHomOverComp (schemeHomOverComp w u₀) ⟨Cp.j, Cp.hj⟩ := by
      apply Subtype.ext
      change uu ≫ (V K M hM c).ι = (k ≫ u₀.1) ≫ Cp.j
      rw [huuV, hu₁, Category.assoc]
    change (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) ⟨uu, huu⟩).1 ≫
      ((genericFibreRestrict R K Cp.f' (fc K M hM c) ⟨(V K M hM c).ι, rfl⟩).1 ≫ Cp.e'.1) = _
    rw [← Category.assoc, ← NeronModelInfra.schemeHomOverComp_coe (genericFibreRestrict R K (fc K M hM c) _ _),
      ← genericFibreRestrict_schemeHomOverComp, hcomp, genericFibreRestrict_schemeHomOverComp,
      genericFibreRestrict_schemeHomOverComp]
    simp only [NeronModelInfra.schemeHomOverComp_coe, Category.assoc]
    have h2 : (genericFibreRestrict R K Cp.f' (M.str i) ⟨Cp.j, Cp.hj⟩).1 ≫ Cp.e'.1 = (M.chart i).1 := by
      rw [← NeronModelInfra.schemeHomOverComp_coe, Cp.comp_eq_chart]
    rw [h2]
    have h3 : (genericFibreRestrict R K (M.str i) (U.ι ≫ T.f) u₀).1 ≫ (M.chart i).1 =
        pullback.map (U.ι ≫ T.f) (specGenericFibreInclusion R K) T.f (specGenericFibreInclusion R K) U.ι (𝟙 _)
          (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫ T.e.1 := by
      rw [← NeronModelInfra.schemeHomOverComp_coe]; exact hc₀
    rw [h3, genericFibreRestrict_incl_val, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [genericFibreRestrict, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.comp_id]
      change pullback.fst (W.ι ≫ T.f) (specGenericFibreInclusion R K) ≫ k ≫ U.ι = _
      rw [hk]
    · simp only [genericFibreRestrict, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
  · apply yc_specializes_of_mem_specialFibre
    change ((uu ≫ fc K M hM c).base ⟨T.y, hyW⟩) = _
    rw [huu, Scheme.Hom.comp_apply]
    exact T.hy

end Reach

section Rel

def Rel' (T : ComponentReading R K gK d ω) (c : Idx K M hM) : Prop :=
  ∃ (W : T.Y.Opens) (hyW : T.y ∈ W) (ε : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c)),
    IsOpenImmersion ε.1 ∧ ε.1.base ⟨T.y, hyW⟩ = yc K M hM c ∧
    (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) ε).1 ≫ (ec K M hM c).1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1

def Rel (c c' : Idx K M hM) : Prop := Rel' K M hM (Tc K M hM hω c) c'

theorem rel_refl (c : Idx K M hM) : Rel K M hM hω c c := by
  refine ⟨⊤, trivial, ⟨(⊤ : (Yc K M hM c).Opens).ι, rfl⟩, ?_, rfl, rfl⟩
  exact (inferInstance : IsOpenImmersion (⊤ : (Yc K M hM c).Opens).ι)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Smooth gK] [IsSeparated gK]
  [LocallyOfFiniteType gK] [QuasiCompact gK] in
theorem genericFibreRestrict_val_congr {Y X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) {g : Y ⟶ Spec (CommRingCat.of R)}
    (φ ψ : SchemeHomOver g f) (h : φ.1 = ψ.1) :
    (genericFibreRestrict R K f g φ).1 = (genericFibreRestrict R K f g ψ).1 := by
  have : φ = ψ := Subtype.ext h
  rw [this]

theorem rel'_comp (T : ComponentReading R K gK d ω) (c c' : Idx K M hM)
    (h1 : Rel' K M hM T c) (h2 : Rel K M hM hω c c') : Rel' K M hM T c' := by
  obtain ⟨W, hyW, ε, hεo, hεy, hεc⟩ := h1
  obtain ⟨W₂, hy₂, ε₂, hε₂o, hε₂y, hε₂c⟩ := h2
  change (Yc K M hM c).Opens at W₂
  change yc K M hM c ∈ W₂ at hy₂
  change SchemeHomOver (W₂.ι ≫ fc K M hM c) (fc K M hM c') at ε₂
  change ε₂.1.base ⟨yc K M hM c, hy₂⟩ = yc K M hM c' at hε₂y
  change (genericFibreRestrict R K (fc K M hM c') (W₂.ι ≫ fc K M hM c) ε₂).1 ≫ (ec K M hM c').1 =
      (genericFibreRestrict R K (fc K M hM c) (W₂.ι ≫ fc K M hM c) ⟨W₂.ι, rfl⟩).1 ≫ (ec K M hM c).1 at hε₂c
  haveI : IsOpenImmersion ε.1 := hεo
  haveI : IsOpenImmersion ε₂.1 := hε₂o
  let W₀ : (W : Scheme.{u}).Opens := ε.1 ⁻¹ᵁ W₂
  let W₃ : T.Y.Opens := W.ι ''ᵁ W₀
  have hy₀ : (⟨T.y, hyW⟩ : ↥W) ∈ W₀ := by
    change ε.1.base ⟨T.y, hyW⟩ ∈ W₂
    rw [hεy]; exact hy₂
  have hy₃ : T.y ∈ W₃ := ⟨⟨T.y, hyW⟩, hy₀, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : (W₃ : Scheme.{u}) ⟶ ↑W, k = (W.ι.isoImage W₀).inv ≫ W₀.ι := ⟨_, rfl⟩
  have hk : k ≫ W.ι = W₃.ι := by rw [hkdef, Category.assoc]; exact Scheme.Hom.isoImage_inv_ι _ _
  obtain ⟨m, hmdef⟩ : ∃ m : (W₃ : Scheme.{u}) ⟶ ↑W₂, m = (W.ι.isoImage W₀).inv ≫ (ε.1 ∣_ W₂) := ⟨_, rfl⟩
  have hmW₂ : m ≫ W₂.ι = k ≫ ε.1 := by
    rw [hmdef, hkdef, Category.assoc, Category.assoc, morphismRestrict_ι]
  haveI : IsOpenImmersion m := by rw [hmdef]; infer_instance
  have hm_over : m ≫ W₂.ι ≫ fc K M hM c = W₃.ι ≫ T.f := by
    rw [← Category.assoc, hmW₂, Category.assoc, ε.2, ← hk, Category.assoc]
  let ε₃ : SchemeHomOver (W₃.ι ≫ T.f) (fc K M hM c') := ⟨m ≫ ε₂.1, by rw [Category.assoc, ε₂.2, hm_over]⟩
  refine ⟨W₃, hy₃, ε₃, ?_, ?_, ?_⟩
  · change IsOpenImmersion (m ≫ ε₂.1); infer_instance
  ·
    change (m ≫ ε₂.1).base ⟨T.y, hy₃⟩ = yc K M hM c'
    rw [Scheme.Hom.comp_apply]
    have hk₀ : k.base ⟨T.y, hy₃⟩ = ⟨T.y, hyW⟩ := by
      apply W.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hk]; rfl
    have hm₀ : m.base ⟨T.y, hy₃⟩ = ⟨yc K M hM c, hy₂⟩ := by
      apply W₂.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, hmW₂, Scheme.Hom.comp_apply, hk₀, hεy]; rfl
    rw [hm₀, hε₂y]
  ·
    have e1 : ε₃ = schemeHomOverComp (⟨m, hm_over⟩ : SchemeHomOver (W₃.ι ≫ T.f) (W₂.ι ≫ fc K M hM c)) ε₂ :=
      Subtype.ext rfl
    rw [e1, genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, hε₂c,
      ← Category.assoc, ← NeronModelInfra.schemeHomOverComp_coe (genericFibreRestrict R K _ _ _),
      ← genericFibreRestrict_schemeHomOverComp]
    have e2 : (genericFibreRestrict R K (fc K M hM c) (W₃.ι ≫ T.f)
        (schemeHomOverComp (⟨m, hm_over⟩ : SchemeHomOver (W₃.ι ≫ T.f) (W₂.ι ≫ fc K M hM c)) ⟨W₂.ι, rfl⟩)).1 =
        (genericFibreRestrict R K (fc K M hM c) (W₃.ι ≫ T.f)
          (schemeHomOverComp (⟨k, by rw [← hk, Category.assoc]⟩ : SchemeHomOver (W₃.ι ≫ T.f) (W.ι ≫ T.f)) ε)).1 := by
      apply genericFibreRestrict_val_congr
      simp only [NeronModelInfra.schemeHomOverComp_coe]
      exact hmW₂
    rw [e2, genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, hεc,
      ← Category.assoc, ← NeronModelInfra.schemeHomOverComp_coe (genericFibreRestrict R K _ _ _),
      ← genericFibreRestrict_schemeHomOverComp]
    congr 1
    apply genericFibreRestrict_val_congr
    simp only [NeronModelInfra.schemeHomOverComp_coe]
    exact hk

end Rel

section Rel2

theorem rel'_of_n_eq (T : ComponentReading R K gK d ω) (c : Idx K M hM)
    (W : T.Y.Opens) (hyW : T.y ∈ W) (u : SchemeHomOver (W.ι ≫ T.f) (fc K M hM c))
    (hu : (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ T.f) u).1 ≫ (ec K M hM c).1 =
      (genericFibreRestrict R K T.f (W.ι ≫ T.f) ⟨W.ι, rfl⟩).1 ≫ T.e.1)
    (hgen : yc K M hM c ⤳ u.1.base ⟨T.y, hyW⟩) (heq : T.n = (Tc K M hM hω c).n) :
    Rel' K M hM T c := by
  obtain ⟨-, h2⟩ := NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes K hω T
    (Tc K M hM hω c) W hyW u hu hgen
  obtain ⟨hpt, W', hW', hyW', hoi⟩ := h2 heq
  refine ⟨W', hyW', ⟨T.Y.homOfLE hW' ≫ u.1, by rw [Category.assoc, u.2, ← Category.assoc, Scheme.homOfLE_ι]⟩,
    hoi, ?_, ?_⟩
  · change (T.Y.homOfLE hW' ≫ u.1).base ⟨T.y, hyW'⟩ = yc K M hM c
    rw [Scheme.Hom.comp_apply, Scheme.homOfLE_apply']
    exact hpt
  · have e1 : (⟨T.Y.homOfLE hW' ≫ u.1, by rw [Category.assoc, u.2, ← Category.assoc, Scheme.homOfLE_ι]⟩ :
        SchemeHomOver (W'.ι ≫ T.f) (fc K M hM c)) =
        schemeHomOverComp (⟨T.Y.homOfLE hW', by rw [← Category.assoc, Scheme.homOfLE_ι]⟩ :
          SchemeHomOver (W'.ι ≫ T.f) (W.ι ≫ T.f)) u := Subtype.ext rfl
    rw [e1, genericFibreRestrict_schemeHomOverComp, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, hu,
      ← Category.assoc, ← NeronModelInfra.schemeHomOverComp_coe (genericFibreRestrict R K _ _ _),
      ← genericFibreRestrict_schemeHomOverComp]
    congr 1
    apply genericFibreRestrict_val_congr
    simp only [NeronModelInfra.schemeHomOverComp_coe]
    exact Scheme.homOfLE_ι _ _

theorem rel_symm (c c' : Idx K M hM) (h : Rel K M hM hω c c') : Rel K M hM hω c' c := by
  obtain ⟨W, hyW, ε, hεo, hεy, hεc⟩ := h
  change (Yc K M hM c).Opens at W
  change yc K M hM c ∈ W at hyW
  change SchemeHomOver (W.ι ≫ fc K M hM c) (fc K M hM c') at ε
  change ε.1.base ⟨yc K M hM c, hyW⟩ = yc K M hM c' at hεy
  change (genericFibreRestrict R K (fc K M hM c') (W.ι ≫ fc K M hM c) ε).1 ≫ (ec K M hM c').1 =
      (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ fc K M hM c) ⟨W.ι, rfl⟩).1 ≫ (ec K M hM c).1 at hεc
  haveI : IsOpenImmersion ε.1 := hεo
  let W' : (Yc K M hM c').Opens := ε.1.opensRange
  have hy' : yc K M hM c' ∈ W' := by rw [← hεy]; exact ⟨_, rfl⟩
  let ι' := ε.1.isoOpensRange

  have h2 : W.ι ≫ fc K M hM c = ε.1 ≫ fc K M hM c' := ε.2.symm
  have h3 : ι'.inv ≫ ε.1 = W'.ι := Scheme.Hom.isoOpensRange_inv_comp _
  have hε'over : (ι'.inv ≫ W.ι) ≫ fc K M hM c = W'.ι ≫ fc K M hM c' :=
    calc (ι'.inv ≫ W.ι) ≫ fc K M hM c = ι'.inv ≫ (W.ι ≫ fc K M hM c) := Category.assoc _ _ _
      _ = ι'.inv ≫ (ε.1 ≫ fc K M hM c') := congrArg (ι'.inv ≫ ·) h2
      _ = (ι'.inv ≫ ε.1) ≫ fc K M hM c' := (Category.assoc _ _ _).symm
      _ = W'.ι ≫ fc K M hM c' := congrArg (· ≫ fc K M hM c') h3
  let ε' : SchemeHomOver (W'.ι ≫ fc K M hM c') (fc K M hM c) := ⟨ι'.inv ≫ W.ι, hε'over⟩
  refine ⟨W', hy', ε', ?_, ?_, ?_⟩
  · change IsOpenImmersion (ι'.inv ≫ W.ι); infer_instance
  · change (ι'.inv ≫ W.ι).base ⟨yc K M hM c', hy'⟩ = yc K M hM c
    have h1 : (⟨yc K M hM c', hy'⟩ : ↥W') = ι'.hom.base ⟨yc K M hM c, hyW⟩ := by
      apply W'.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.isoOpensRange_hom_ι, hεy]; rfl
    rw [h1, ← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]; rfl
  ·
    change (genericFibreRestrict R K (fc K M hM c) (W'.ι ≫ fc K M hM c') ε').1 ≫ (ec K M hM c).1 =
      (genericFibreRestrict R K (fc K M hM c') (W'.ι ≫ fc K M hM c') ⟨W'.ι, rfl⟩).1 ≫ (ec K M hM c').1
    let h : SchemeHomOver (W.ι ≫ fc K M hM c) (W'.ι ≫ fc K M hM c') :=
      ⟨ι'.hom, by rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, ε.2]⟩
    haveI : IsIso (genericFibreRestrict R K (W'.ι ≫ fc K M hM c') (W.ι ≫ fc K M hM c) h).1 := by
      change IsIso (pullback.lift (pullback.fst (W.ι ≫ fc K M hM c) (specGenericFibreInclusion R K) ≫ ι'.hom)
        (pullback.snd _ _) _)
      have : pullback.lift (pullback.fst (W.ι ≫ fc K M hM c) (specGenericFibreInclusion R K) ≫ ι'.hom)
          (pullback.snd (W.ι ≫ fc K M hM c) (specGenericFibreInclusion R K)) (by rw [Category.assoc, h.2, pullback.condition]) =
          pullback.map (W.ι ≫ fc K M hM c) (specGenericFibreInclusion R K) (W'.ι ≫ fc K M hM c')
            (specGenericFibreInclusion R K) ι'.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, h.2])
            ((Category.comp_id _).trans (Category.id_comp _).symm) := by
        apply pullback.hom_ext <;> simp [pullback.map]
      rw [this]; infer_instance
    have eA : (genericFibreRestrict R K (W'.ι ≫ fc K M hM c') (W.ι ≫ fc K M hM c) h).1 ≫
        (genericFibreRestrict R K (fc K M hM c) (W'.ι ≫ fc K M hM c') ε').1 =
        (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ fc K M hM c) (schemeHomOverComp h ε')).1 := by
      rw [genericFibreRestrict_schemeHomOverComp]; rfl
    have eB : (genericFibreRestrict R K (W'.ι ≫ fc K M hM c') (W.ι ≫ fc K M hM c) h).1 ≫
        (genericFibreRestrict R K (fc K M hM c') (W'.ι ≫ fc K M hM c') ⟨W'.ι, rfl⟩).1 =
        (genericFibreRestrict R K (fc K M hM c') (W.ι ≫ fc K M hM c) (schemeHomOverComp h ⟨W'.ι, rfl⟩)).1 := by
      rw [genericFibreRestrict_schemeHomOverComp]; rfl
    have e1 : (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ fc K M hM c) (schemeHomOverComp h ε')).1 =
        (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ fc K M hM c) ⟨W.ι, rfl⟩).1 := by
      apply genericFibreRestrict_val_congr
      simp only [NeronModelInfra.schemeHomOverComp_coe]
      change ι'.hom ≫ ι'.inv ≫ W.ι = W.ι
      rw [Iso.hom_inv_id_assoc]
    have e2 : (genericFibreRestrict R K (fc K M hM c') (W.ι ≫ fc K M hM c) (schemeHomOverComp h ⟨W'.ι, rfl⟩)).1 =
        (genericFibreRestrict R K (fc K M hM c') (W.ι ≫ fc K M hM c) ε).1 := by
      apply genericFibreRestrict_val_congr
      simp only [NeronModelInfra.schemeHomOverComp_coe]
      exact Scheme.Hom.isoOpensRange_hom_ι _
    refine (cancel_epi (genericFibreRestrict R K (W'.ι ≫ fc K M hM c') (W.ι ≫ fc K M hM c) h).1).mp ?_
    set X := (genericFibreRestrict R K (W'.ι ≫ fc K M hM c') (W.ι ≫ fc K M hM c) h).1 with hX
    calc X ≫ (genericFibreRestrict R K (fc K M hM c) (W'.ι ≫ fc K M hM c') ε').1 ≫ (ec K M hM c).1
        = (X ≫ (genericFibreRestrict R K (fc K M hM c) (W'.ι ≫ fc K M hM c') ε').1) ≫ (ec K M hM c).1 :=
          (Category.assoc _ _ _).symm
      _ = (genericFibreRestrict R K (fc K M hM c) (W.ι ≫ fc K M hM c) ⟨W.ι, rfl⟩).1 ≫ (ec K M hM c).1 := by
          rw [eA, e1]
      _ = (genericFibreRestrict R K (fc K M hM c') (W.ι ≫ fc K M hM c) ε).1 ≫ (ec K M hM c').1 := hεc.symm
      _ = (X ≫ (genericFibreRestrict R K (fc K M hM c') (W'.ι ≫ fc K M hM c') ⟨W'.ι, rfl⟩).1) ≫
            (ec K M hM c').1 := by rw [eB, e2]
      _ = X ≫ (genericFibreRestrict R K (fc K M hM c') (W'.ι ≫ fc K M hM c') ⟨W'.ι, rfl⟩).1 ≫ (ec K M hM c').1 :=
          Category.assoc _ _ _

end Rel2

section Final

variable (LXK : RelativeGroupLaw K gK) (hpts : M.CatchesIndexOnePoints)

include LXK hpts in
theorem nonempty_idx : Nonempty (Idx K M hM) := by
  obtain ⟨i, U, hU, u₀, -⟩ := NeronModelInfra.exists_nhds_extension_chart_of_catchesIndexOnePoints K M
    (fun i => (hM i).2.2.1) hpts (𝟙 (Spec (CommRingCat.of R)))
    (LXK.one (pullback.snd (𝟙 _) (specGenericFibreInclusion R K))) (IsLocalRing.closedPoint R) rfl
    (fun y _ h => h)
  set Cp := Cpl K M hM i
  set p : ↥Cp.Y' := (u₀.1 ≫ Cp.j).base ⟨IsLocalRing.closedPoint R, hU⟩ with hp
  have hps : Cp.f'.base p = IsLocalRing.closedPoint R := by
    rw [hp, ← Scheme.Hom.comp_apply, Category.assoc, Cp.hj, u₀.2, Scheme.Hom.comp_apply]
    rfl
  obtain ⟨ξ, ⟨⟨hξs, hξmax⟩, -⟩, -⟩ :=
    (NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens Cp.f').2.1 p hps
  exact ⟨⟨i, ⟨ξ, hξs, hξmax⟩⟩⟩

include hfin hM hω LXK hpts in

theorem exists_D : ∃ D : MinimalComponentData R K gK d ω, D.IsOmegaMinimal := by
  classical
  haveI : Finite (Idx K M hM) := finite_idx K M hfin hM
  haveI : Nonempty (Idx K M hM) := nonempty_idx K M hM LXK hpts

  obtain ⟨c₀, hc₀⟩ := Finite.exists_min (fun c : Idx K M hM => (Tc K M hM hω c).n)
  set n₀ := (Tc K M hM hω c₀).n with hn₀

  let I₁ := {c : Idx K M hM // (Tc K M hM hω c).n = n₀}
  haveI : Nonempty I₁ := ⟨⟨c₀, rfl⟩⟩
  let s : Setoid I₁ :=
    { r := fun a b => Rel K M hM hω a.1 b.1
      iseqv :=
        { refl := fun a => rel_refl K M hM hω a.1
          symm := fun h => rel_symm K M hM hω _ _ h
          trans := fun h h' => rel'_comp K M hM hω _ _ _ h h' } }
  let Q := Quotient s
  haveI : Finite Q := Quotient.finite s
  haveI : Nonempty Q := ⟨Quotient.mk s (Classical.arbitrary I₁)⟩
  let rep : Q → I₁ := fun q => q.out
  have hrep : ∀ q : Q, Quotient.mk s (rep q) = q := fun q => Quotient.out_eq q
  have hrel_of_mk_eq : ∀ a b : I₁, Quotient.mk s a = Quotient.mk s b → Rel K M hM hω a.1 b.1 :=
    fun a b h => Quotient.exact h

  haveI : ∀ c : Idx K M hM, QuasiCompact (fc K M hM c) := fun c => by
    haveI : NoetherianSpace ↥(Yc K M hM c) := NoetherianSpace.set _
    infer_instance
  refine ⟨{ ι := Q, finite := inferInstance, nonempty := inferInstance, C := fun q => Tc K M hM hω (rep q).1,
            isSeparated := fun q => inferInstance, quasiCompact := fun q => inferInstance,
            isIso := fun q => inferInstance, hgen := fun q => yc_specializes_of_mem_specialFibre K M hM (rep q).1, pairwise_inequivalent := ?_ }, ?_, ?_⟩
  ·
    intro q q' hne U hyU u heq
    apply hne
    have hsp : (fc K M hM (rep q').1).base (u.1.base ⟨yc K M hM (rep q).1, hyU⟩) = IsLocalRing.closedPoint R := by
      rw [← Scheme.Hom.comp_apply, u.2, Scheme.Hom.comp_apply]
      exact componentPoint_maps_to_closedPoint K M hM (rep q).1
    have hg : yc K M hM (rep q').1 ⤳ u.1.base ⟨yc K M hM (rep q).1, hyU⟩ := yc_specializes_of_mem_specialFibre K M hM (rep q').1 _ hsp
    have hn : (Tc K M hM hω (rep q).1).n = (Tc K M hM hω (rep q').1).n := (rep q).2.trans (rep q').2.symm
    have r : Rel K M hM hω (rep q).1 (rep q').1 :=
      rel'_of_n_eq K M hM hω (Tc K M hM hω (rep q).1) (rep q').1 U hyU u heq hg hn
    rw [← hrep q, ← hrep q']
    exact Quotient.sound r
  ·
    intro q T
    obtain ⟨c, W, hyW, u, hu, hg⟩ := reach K M hM hpts T
    have h1 := (NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes K hω T
      (Tc K M hM hω c) W hyW u hu hg).1
    have h0 : (Tc K M hM hω (rep q).1).n ≤ (Tc K M hM hω c).n := by rw [(rep q).2]; exact hc₀ c
    exact h0.trans h1
  ·
    rintro T ⟨q₀, hT⟩
    obtain ⟨c, W, hyW, u, hu, hg⟩ := reach K M hM hpts T
    have h1 := (NeronModelInfra.ComponentReading.n_le_n_and_isOpenImmersion_of_n_eq_of_specializes K hω T
      (Tc K M hM hω c) W hyW u hu hg).1
    have hTn : T.n = n₀ := hT.trans (rep q₀).2
    have hc : (Tc K M hM hω c).n = n₀ := le_antisymm (h1.trans hTn.le) (hc₀ c)
    have heq : T.n = (Tc K M hM hω c).n := hTn.trans hc.symm
    have r1 : Rel' K M hM T c := rel'_of_n_eq K M hM hω T c W hyW u hu hg heq
    let c1 : I₁ := ⟨c, hc⟩
    let q := Quotient.mk s c1
    have r2 : Rel K M hM hω c (rep q).1 := by
      apply rel_symm
      exact hrel_of_mk_eq (rep q) c1 (hrep q)
    exact ⟨q, rel'_comp K M hM hω T c (rep q).1 r1 r2⟩

end Final

end Main

end MinimalComponentAssembly
p2m_reactivate "FermatProofs.MinimalComponentExistence.MinimalComponentAssembly"

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) :
    ∃ D : MinimalComponentData R K gK d ω, D.IsOmegaMinimal :=
  MinimalComponentAssembly.exists_D K M hfin hM hω LXK hpts

end
p2m_reactivate "FermatProofs.MinimalComponentExistence.MinimalComponentAssembly"
end MinimalComponentExistence
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite GoodReductionJacobian open AlgebraicGeometry hiding exists_isOpenImmersion_of_isIso_stalkMap_of_locallyOfFiniteType open NeronModelInfra hiding exists_nhds_extension_chart_of_catchesIndexOnePoints exists_isOpenImmersion_model_isIso_genericFibre_of_isOpenImmersion_chart isIndexOneExtension_stalk_of_smooth_of_forall_specializes

universe u

theorem NeronModelInfra.exists_minimalComponentData_isOmegaMinimal_of_catchesIndexOnePoints
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤) :
    ∃ D : MinimalComponentData R K gK d ω, D.IsOmegaMinimal := by p2m_exact_reverting @_root_.FermatProofs.MinimalComponentExistence.solution
end
