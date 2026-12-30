import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronAdditiveOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronIntegralTopForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronOrderComparison
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronTopFormMapComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronBasisTopFormGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.BaseChange.StalkOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.KaehlerDifferentials.BaseChangeLocalization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.ComponentReadingTopFormBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.StalkFractionField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.StalkIndexOneExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Etale.FormallyEtaleOfKaehlerBijective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.TopDifferentialsAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.LocalExtensionToChart
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.SpecialFibreMaximalPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.ComponentReadingExistence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.TranslationExtensionFormallySmooth
section
namespace FermatProofs.TopFormOrderIndexOne

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder
open scoped TensorProduct

namespace TopFormOrderBaseChange

lemma map_two_towers (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K] [Field K'] [Algebra R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [Algebra R O₀]
    [Field F₀] [Algebra O₀ F₀] [Algebra K F₀] [Algebra R F₀] [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    [CommRing O] [Algebra R' O]
    [Field F] [Algebra O F] [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' K' F]
    [Algebra O₀ O] [Algebra R O] [IsScalarTower R O₀ O] [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (x : Ω[O₀⁄R]) :
    KaehlerDifferential.map K K' F₀ F (KaehlerDifferential.map R K O₀ F₀ x) =
      KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O x)) := by
  have key : ∀ x ∈ Submodule.span O₀ (Set.range (KaehlerDifferential.D R O₀)),
      KaehlerDifferential.map K K' F₀ F (KaehlerDifferential.map R K O₀ F₀ x) =
      KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O x)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      simp only [KaehlerDifferential.map_D]
      congr 1
      rw [← IsScalarTower.algebraMap_apply O₀ F₀ F, Algebra.algebraMap_self, RingHom.id_apply,
        ← IsScalarTower.algebraMap_apply O₀ O F]
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul s y _ hy =>
      rw [(KaehlerDifferential.map R K O₀ F₀).map_smul s y, (KaehlerDifferential.map R R O₀ O).map_smul s y,
        ← IsScalarTower.algebraMap_smul F₀ s ((KaehlerDifferential.map R K O₀ F₀) y),
        (KaehlerDifferential.map K K' F₀ F).map_smul, hy,
        ← IsScalarTower.algebraMap_smul O s ((KaehlerDifferential.map R R O₀ O) y),
        (KaehlerDifferential.map R R' O O).map_smul, (KaehlerDifferential.map R' K' O F).map_smul,
        ← IsScalarTower.algebraMap_smul F (algebraMap O₀ F₀ s),
        ← IsScalarTower.algebraMap_smul F (algebraMap O₀ O s),
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact key x (by rw [KaehlerDifferential.span_range_derivation]; trivial)

lemma addOrd_pow (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L] {x : L} (hx : x ≠ 0) (n : ℕ) :
    addOrd O L (x ^ n) = n * addOrd O L x := by
  obtain ⟨hmul, -, hunit, -⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O L
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← map_one (algebraMap O L)]
    exact (hunit 1 one_ne_zero).mpr isUnit_one
  | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero n hx) hx, ih]; push_cast; ring

end TopFormOrderBaseChange

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution
    (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K] [Algebra R K] [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [Algebra R O] [IsScalarTower R O₀ O] [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (d : ℕ) (b : Module.Basis (Fin d) O₀ (Ω[O₀⁄R]))
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O))
    (hρ : (letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
      topFormMap R' K' O F d (exteriorPower.ιMulti O d
        (fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b i))))) ≠ 0)
    (a : F₀) (ha : a ≠ 0) :
    letI := moduleAlong O₀ F₀ (⋀[F₀]^d (Ω[F₀⁄K]))
    letI := moduleAlong F₀ F (⋀[F]^d (Ω[F⁄K']))
    ord R' K' O d F (topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b))) =
      ord R K O₀ d F₀ (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) := by
  classical
  letI iO₀ := moduleAlong O₀ F₀ (⋀[F₀]^d (Ω[F₀⁄K]))
  letI iF₀ := moduleAlong F₀ F (⋀[F]^d (Ω[F⁄K']))
  letI iO := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))

  obtain ⟨hmul₀, hnn₀, hunit₀, hunif₀⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O₀ F₀
  obtain ⟨hmul, hnn, hunit, hunif⟩ := addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O F

  let e : (O ⊗[O₀] Ω[O₀⁄R]) ≃ₗ[O] Ω[O⁄R'] := LinearEquiv.ofBijective _ hbc
  let c : Module.Basis (Fin d) O (Ω[O⁄R']) := (Algebra.TensorProduct.basis O b).map e
  have hc : (c : Fin d → Ω[O⁄R']) =
      fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b i)) := by
    funext i
    show e (Algebra.TensorProduct.basis O b i) = _
    rw [Algebra.TensorProduct.basis_apply]
    show ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O)
      ((1 : O) ⊗ₜ[O₀] b i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul, LinearMap.restrictScalars_apply]

  obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ⋀[F₀]^d (Ω[F₀⁄K]), ρ₀ = topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b) :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ⋀[F]^d (Ω[F⁄K']), ρ = topFormMap R' K' O F d (exteriorPower.ιMulti O d c) := ⟨_, rfl⟩

  have hT : topFormMap K K' F₀ F d ρ₀ = ρ := by
    rw [hρ₀def, hρdef]
    show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K' F₀ F d)
        (exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R K O₀ F₀ d) (exteriorPower.ιMulti O₀ d b)) =
      exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti O d c)
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong K K' F₀ F d)
        (exteriorPower.ιMulti F₀ d (fun i => KaehlerDifferential.map R K O₀ F₀ (b i))) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    show exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map K K' F₀ F (KaehlerDifferential.map R K O₀ F₀ (b i))) =
      exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (c i))
    congr 1
    funext i
    rw [hc]
    exact TopFormOrderBaseChange.map_two_towers R R' K K' O₀ O F₀ F (b i)

  have hρ' : ρ ≠ 0 := by rw [hρdef, hc]; exact hρ
  have hρ₀ : ρ₀ ≠ 0 := by
    intro h0; apply hρ'; rw [← hT, h0, map_zero]

  have hω : topFormMap K K' F₀ F d (a • ρ₀) = algebraMap F₀ F a • ρ := by
    rw [map_smul, hT]; rfl

  have haF : algebraMap F₀ F a ≠ 0 := (map_ne_zero_iff _ (algebraMap F₀ F).injective).mpr ha
  have hω' : topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) =
      algebraMap F₀ F a • topFormMap R' K' O F d (exteriorPower.ιMulti O d c) := by
    rw [← hρ₀def, hω, hρdef]
  have hρc : topFormMap R' K' O F d (exteriorPower.ιMulti O d c) ≠ 0 := by rw [← hρdef]; exact hρ'
  have hρb : topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b) ≠ 0 := by rw [← hρ₀def]; exact hρ₀
  rw [hω', (integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d c).2 _ haF hρc,
    (integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b).2 _ ha hρb]

  have key : ∀ x : O₀, x ≠ 0 →
      addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ x)) = addOrd O₀ F₀ (algebraMap O₀ F₀ x) := by
    intro x hx
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπm : IsLocalRing.maximalIdeal R = Ideal.span {π} := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ

    have hπO₀ : IsLocalRing.maximalIdeal O₀ = Ideal.span {algebraMap R O₀ π} := by
      rw [← hO₀, hπm, Ideal.map_span, Set.image_singleton]
    have hπR' : IsLocalRing.maximalIdeal R' = Ideal.span {algebraMap R R' π} := by
      rw [← hRR', hπm, Ideal.map_span, Set.image_singleton]
    have h1O₀ : addOrd O₀ F₀ (algebraMap O₀ F₀ (algebraMap R O₀ π)) = 1 := hunif₀ R hO₀ π hπm
    have h1O : addOrd O F (algebraMap O F (algebraMap R' O (algebraMap R R' π))) = 1 := hunif R' hO _ hπR'

    have hirr₀ : Irreducible (algebraMap R O₀ π) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hπO₀
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hirr₀

    have hπ₀F₀ : algebraMap O₀ F₀ (algebraMap R O₀ π) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hirr₀.ne_zero
    have hxF₀ : algebraMap O₀ F₀ x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hx
    have huF₀ : algebraMap O₀ F₀ (u : O₀) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr u.ne_zero

    have e₀ : addOrd O₀ F₀ (algebraMap O₀ F₀ x) = n := by
      have := congrArg (fun y => addOrd O₀ F₀ (algebraMap O₀ F₀ y)) hu
      simp only [map_mul, map_pow] at this
      rw [hmul₀ _ _ hxF₀ huF₀, (hunit₀ _ u.ne_zero).mpr u.isUnit, add_zero,
        TopFormOrderBaseChange.addOrd_pow O₀ F₀ hπ₀F₀, h1O₀, mul_one] at this
      exact this

    have hOF : ∀ y : O₀, algebraMap F₀ F (algebraMap O₀ F₀ y) = algebraMap O F (algebraMap O₀ O y) := by
      intro y
      rw [← IsScalarTower.algebraMap_apply O₀ F₀ F, ← IsScalarTower.algebraMap_apply O₀ O F]

    have huO : algebraMap O₀ O x * algebraMap O₀ O (u : O₀) = (algebraMap R' O (algebraMap R R' π)) ^ n := by
      rw [← map_mul, hu, map_pow, ← IsScalarTower.algebraMap_apply R O₀ O, IsScalarTower.algebraMap_apply R R' O]
    have hπO : algebraMap R' O (algebraMap R R' π) ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_a_field O
      rw [← hO, hπR', Ideal.map_span, Set.image_singleton, h0, Ideal.span_singleton_eq_bot]
    have huOunit : IsUnit (algebraMap O₀ O (u : O₀)) := u.isUnit.map _
    have hxO : algebraMap O₀ O x ≠ 0 := by
      intro h0
      have : (algebraMap R' O (algebraMap R R' π)) ^ n = 0 := by rw [← huO, h0, zero_mul]
      exact pow_ne_zero n hπO this
    have hπOF : algebraMap O F (algebraMap R' O (algebraMap R R' π)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hπO
    have hxOF : algebraMap O F (algebraMap O₀ O x) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr hxO
    have huOF : algebraMap O F (algebraMap O₀ O (u : O₀)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr huOunit.ne_zero
    have e₁ : addOrd O F (algebraMap O F (algebraMap O₀ O x)) = n := by
      have := congrArg (fun y => addOrd O F (algebraMap O F y)) huO
      simp only [map_mul, map_pow] at this
      rw [hmul _ _ hxOF huOF, (hunit _ huOunit.ne_zero).mpr huOunit, add_zero,
        TopFormOrderBaseChange.addOrd_pow O F hπOF, h1O, mul_one] at this
      exact this
    rw [hOF, e₁, e₀]

  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := O₀) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF₀ : algebraMap O₀ F₀ y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hy0
  have hx0 : x ≠ 0 := by
    intro h0; apply ha; rw [← hxy, h0, map_zero, zero_div]
  have hxF₀ : algebraMap O₀ F₀ x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O₀ F₀)).mpr hx0
  have hay : a * algebraMap O₀ F₀ y = algebraMap O₀ F₀ x := by
    rw [← hxy, div_mul_cancel₀ _ hyF₀]

  have e₂ : addOrd O₀ F₀ a + addOrd O₀ F₀ (algebraMap O₀ F₀ y) = addOrd O₀ F₀ (algebraMap O₀ F₀ x) := by
    rw [← hmul₀ _ _ ha hyF₀, hay]

  have hyF : algebraMap F₀ F (algebraMap O₀ F₀ y) ≠ 0 := (map_ne_zero_iff _ (algebraMap F₀ F).injective).mpr hyF₀
  have e₃ : addOrd O F (algebraMap F₀ F a) + addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ y)) =
      addOrd O F (algebraMap F₀ F (algebraMap O₀ F₀ x)) := by
    rw [← hmul _ _ haF hyF, ← map_mul, hay]
  rw [key x hx0, key y hy0] at e₃
  linarith
end TopFormOrderIndexOne
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct NeronModelInfra.TopFormOrder

theorem NeronModelInfra.TopFormOrder.ord_topFormMap_eq_ord_of_map_maximalIdeal_eq
    (R R' K K' O₀ O F₀ F : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K] [Algebra R K] [IsFractionRing R K] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    [Algebra K K'] [Algebra R K'] [IsScalarTower R K K'] [IsScalarTower R R' K']
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [Algebra R O] [IsScalarTower R O₀ O] [IsScalarTower R R' O]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F]
    [Algebra K F] [IsScalarTower K K' F] [IsScalarTower K F₀ F]
    (d : ℕ) (b : Module.Basis (Fin d) O₀ (Ω[O₀⁄R]))
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O))
    (hρ : (letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
      topFormMap R' K' O F d (exteriorPower.ιMulti O d
        (fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b i))))) ≠ 0)
    (a : F₀) (ha : a ≠ 0) :
    letI := moduleAlong O₀ F₀ (⋀[F₀]^d (Ω[F₀⁄K]))
    letI := moduleAlong F₀ F (⋀[F]^d (Ω[F⁄K']))
    ord R' K' O d F (topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b))) =
      ord R K O₀ d F₀ (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b)) := by p2m_exact_reverting @_root_.FermatProofs.TopFormOrderIndexOne.solution
end
section
namespace FermatProofs.TopFormOrderBaseChange₂

set_option autoImplicit false

universe u

open TensorProduct NeronModelInfra.TopFormOrder

namespace TopFormMapTower

theorem kaehlerMap_kaehlerMap
    (R₁ R₂ R₃ O₁ O₂ O₃ : Type u) [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [CommRing O₁] [CommRing O₂] [CommRing O₃]
    [Algebra R₁ R₂] [Algebra R₂ R₃] [Algebra R₁ R₃] [IsScalarTower R₁ R₂ R₃]
    [Algebra R₁ O₁] [Algebra R₂ O₂] [Algebra R₃ O₃]
    [Algebra O₁ O₂] [Algebra O₂ O₃] [Algebra O₁ O₃] [IsScalarTower O₁ O₂ O₃]
    [Algebra R₁ O₂] [IsScalarTower R₁ O₁ O₂] [IsScalarTower R₁ R₂ O₂]
    [Algebra R₂ O₃] [IsScalarTower R₂ O₂ O₃] [IsScalarTower R₂ R₃ O₃]
    [Algebra R₁ O₃] [IsScalarTower R₁ O₁ O₃] [IsScalarTower R₁ R₃ O₃]
    (x : Ω[O₁⁄R₁]) :
    KaehlerDifferential.map R₂ R₃ O₂ O₃ (KaehlerDifferential.map R₁ R₂ O₁ O₂ x) =
      KaehlerDifferential.map R₁ R₃ O₁ O₃ x := by
  have hx : x ∈ Submodule.span O₁ (Set.range (KaehlerDifferential.D R₁ O₁)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨o, rfl⟩ := hx
      simp only [KaehlerDifferential.map_D]
      rw [← IsScalarTower.algebraMap_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul o x _ hx =>
      rw [LinearMap.map_smul, LinearMap.map_smul, ← hx,
        ← algebraMap_smul O₂ o (KaehlerDifferential.map R₁ R₂ O₁ O₂ x),
        LinearMap.map_smul, algebraMap_smul]

theorem topFormMap_ιMulti (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F] (d : ℕ) (v : Fin d → Ω[O⁄R']) :
    topFormMap R' K' O F d (exteriorPower.ιMulti O d v) =
      exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (v i)) := by
  letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
  show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti O d v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end TopFormMapTower

open TopFormMapTower in
set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem solution

    (R K R' K' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K'] [Algebra R K']
    [IsScalarTower R K K'] [IsScalarTower R R' K']

    (O₀ F₀ : Type u)
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    (d : ℕ) (b₀ : Module.Basis (Fin d) O₀ (Ω[O₀⁄R])) (a : F₀) (ha : a ≠ 0)

    (O₁ O' : Type u)
    [CommRing O₁] [Algebra R O₁]
    [CommRing O'] [IsDomain O'] [Algebra R' O'] [Algebra O₁ O'] [Algebra R O']
    [IsScalarTower R O₁ O'] [IsScalarTower R R' O']
    (b₁ : Module.Basis (Fin d) O₁ (Ω[O₁⁄R])) (w₁ : O₁ˣ) (m : ℤ)
    (hbc' : Function.Bijective
      ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ KaehlerDifferential.mapBaseChange R O₁ O'))

    (O F : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra R O] [IsScalarTower R R' O]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [IsScalarTower R O₀ O]
    [Algebra O' O] [IsScalarTower R' O' O] [Algebra O₁ O] [IsScalarTower O₁ O' O] [IsScalarTower R O₁ O]
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O))
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F] [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower K K' F]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F] [IsScalarTower K F₀ F]
    [Algebra O₁ F] [IsScalarTower O₁ O F] [IsScalarTower R O₁ F]

    (σ : ⋀[F]^d (Ω[F⁄K]))
    (hT : σ = (algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m) •
        topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁))
    (hX : topFormMap K K' F F d σ =
        topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b₀)))
    (hmin : addOrd O₀ F₀ a ≤ m) :
    m = addOrd O₀ F₀ a ∧ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O) := by
  classical

  haveI : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R K F, IsScalarTower.algebraMap_eq R K K', ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq K K' F])
  haveI : IsScalarTower O₁ O' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq O₁ O F, IsScalarTower.algebraMap_eq O₁ O' O,
      IsScalarTower.algebraMap_eq O' O F, RingHom.comp_assoc])
  haveI : IsScalarTower R O' F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R O F, IsScalarTower.algebraMap_eq R R' O, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R' O F, IsScalarTower.algebraMap_eq R' O' F, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R R' O'])

  set ϖ' : R' := algebraMap R R' ϖ with hϖ'def
  have hϖ' : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ'} := by
    rw [← hRR', hϖ, Ideal.map_span, Set.image_singleton]

  let eO : (O ⊗[O₀] Ω[O₀⁄R]) ≃ₗ[O] Ω[O⁄R'] := LinearEquiv.ofBijective _ hbc
  let b : Module.Basis (Fin d) O (Ω[O⁄R']) := (Algebra.TensorProduct.basis O b₀).map eO
  have hbcoe : (b : Fin d → Ω[O⁄R']) =
      fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b₀ i)) := by
    funext i
    show eO (Algebra.TensorProduct.basis O b₀ i) = _
    rw [Algebra.TensorProduct.basis_apply]
    show ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O)
      ((1 : O) ⊗ₜ[O₀] b₀ i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul, LinearMap.restrictScalars_apply]

  let eO' : (O' ⊗[O₁] Ω[O₁⁄R]) ≃ₗ[O'] Ω[O'⁄R'] := LinearEquiv.ofBijective _ hbc'
  let b' : Module.Basis (Fin d) O' (Ω[O'⁄R']) := (Algebra.TensorProduct.basis O' b₁).map eO'
  have hb'coe : ∀ i, b' i = KaehlerDifferential.map R R' O₁ O' (b₁ i) := by
    intro i
    show eO' (Algebra.TensorProduct.basis O' b₁ i) = _
    rw [Algebra.TensorProduct.basis_apply]
    show ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ KaehlerDifferential.mapBaseChange R O₁ O')
      ((1 : O') ⊗ₜ[O₁] b₁ i) = _
    rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul, LinearMap.restrictScalars_apply]
    exact kaehlerMap_kaehlerMap R R R' O₁ O' O' (b₁ i)

  have hgen : topFormMap K K' F F d (topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁)) =
      topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
    rw [topFormMap_topFormMap R K K' O₁ F F d, ← topFormMap_topFormMap R R' K' O₁ O' F d,
      topFormMap_ιMulti R R' O₁ O' d,
      show (⇑b' : Fin d → Ω[O'⁄R']) = fun i => KaehlerDifferential.map R R' O₁ O' (b₁ i) from funext hb'coe]

  set u : O'ˣ := Units.map (algebraMap O₁ O').toMonoidHom w₁ with hudef
  have hu : (u : O') = algebraMap O₁ O' (w₁ : O₁) := rfl
  have hcoef : algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m =
      algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ') ^ m := by
    rw [hu, ← IsScalarTower.algebraMap_apply O₁ O' F, hϖ'def, ← IsScalarTower.algebraMap_apply R R' O',
      ← IsScalarTower.algebraMap_apply R O' F, ← IsScalarTower.algebraMap_apply R O₁ F]
  have hσ' : topFormMap K K' F F d σ =
      (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ') ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
    rw [hT, LinearMap.map_smul, hgen, hcoef]
    try rfl

  obtain ⟨hle, hiff⟩ :=
    NeronModelInfra.TopFormOrder.le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R' K' O' O F ϖ' hϖ' hO d b' b m u (topFormMap K K' F F d σ) hσ'

  have hρO : topFormMap R' K' O F d (exteriorPower.ιMulti O d
      (fun i => KaehlerDifferential.map R R' O O (KaehlerDifferential.map R R O₀ O (b₀ i)))) ≠ 0 := by
    rw [← hbcoe]
    exact (NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d b).1
  have hord1 := NeronModelInfra.TopFormOrder.ord_topFormMap_eq_ord_of_map_maximalIdeal_eq
    R R' K K' O₀ O F₀ F hRR' hO₀ hO d b₀ hbc hρO a ha
  have hρ₀ := (NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R K O₀ F₀ d b₀).1
  have hord2 := (NeronModelInfra.TopFormOrder.integralTopForms_eq_span_and_ord_smul_of_basis R K O₀ F₀ d b₀).2 a ha hρ₀
  have hordσ : ord R' K' O d F (topFormMap K K' F F d σ) = addOrd O₀ F₀ a := by
    rw [hX]
    exact hord1.trans hord2
  have hm : m = addOrd O₀ F₀ a := le_antisymm (hordσ ▸ hle) hmin
  exact ⟨hm, hiff.mp (by rw [hordσ, hm])⟩
end TopFormOrderBaseChange₂
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct NeronModelInfra.TopFormOrder

theorem NeronModelInfra.TopFormOrder.eq_addOrd_and_bijective_mapBaseChange_of_topFormMap_eq_of_addOrd_le

    (R K R' K' : Type u)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
    (hRR' : Ideal.map (algebraMap R R') (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal R')
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] [Algebra K K'] [Algebra R K']
    [IsScalarTower R K K'] [IsScalarTower R R' K']

    (O₀ F₀ : Type u)
    [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra R O₀] [IsLocalHom (algebraMap R O₀)]
    (hO₀ : Ideal.map (algebraMap R O₀) (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal O₀)
    [Field F₀] [Algebra O₀ F₀] [IsFractionRing O₀ F₀] [Algebra K F₀] [Algebra R F₀]
    [IsScalarTower R O₀ F₀] [IsScalarTower R K F₀]
    (d : ℕ) (b₀ : Module.Basis (Fin d) O₀ (Ω[O₀⁄R])) (a : F₀) (ha : a ≠ 0)

    (O₁ O' : Type u)
    [CommRing O₁] [Algebra R O₁]
    [CommRing O'] [IsDomain O'] [Algebra R' O'] [Algebra O₁ O'] [Algebra R O']
    [IsScalarTower R O₁ O'] [IsScalarTower R R' O']
    (b₁ : Module.Basis (Fin d) O₁ (Ω[O₁⁄R])) (w₁ : O₁ˣ) (m : ℤ)
    (hbc' : Function.Bijective
      ((KaehlerDifferential.map R R' O' O').restrictScalars O' ∘ₗ KaehlerDifferential.mapBaseChange R O₁ O'))

    (O F : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra R O] [IsScalarTower R R' O]
    [Algebra O₀ O] [IsLocalHom (algebraMap O₀ O)] [IsScalarTower R O₀ O]
    [Algebra O' O] [IsScalarTower R' O' O] [Algebra O₁ O] [IsScalarTower O₁ O' O] [IsScalarTower R O₁ O]
    (hbc : Function.Bijective
      ((KaehlerDifferential.map R R' O O).restrictScalars O ∘ₗ KaehlerDifferential.mapBaseChange R O₀ O))
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F] [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    [Algebra K F] [Algebra R F] [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower K K' F]
    [Algebra F₀ F] [Algebra O₀ F] [IsScalarTower O₀ O F] [IsScalarTower O₀ F₀ F] [IsScalarTower K F₀ F]
    [Algebra O₁ F] [IsScalarTower O₁ O F] [IsScalarTower R O₁ F]

    (σ : ⋀[F]^d (Ω[F⁄K]))
    (hT : σ = (algebraMap O₁ F (w₁ : O₁) * algebraMap O₁ F (algebraMap R O₁ ϖ) ^ m) •
        topFormMap R K O₁ F d (exteriorPower.ιMulti O₁ d b₁))
    (hX : topFormMap K K' F F d σ =
        topFormMap K K' F₀ F d (a • topFormMap R K O₀ F₀ d (exteriorPower.ιMulti O₀ d b₀)))
    (hmin : addOrd O₀ F₀ a ≤ m) :
    m = addOrd O₀ F₀ a ∧ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O) := by p2m_exact_reverting @_root_.FermatProofs.TopFormOrderBaseChange₂.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem solution
    {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (p : ↥(pullback z f))
    [Algebra R (Z.presheaf.stalk ((pullback.fst z f).base p))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z f).base p) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z f).base p)))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base p))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base p) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base p)))))
    [Algebra R ((pullback z f).presheaf.stalk p)] :
    letI : Algebra (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk p) :=
      ((pullback.fst z f).stalkMap p).hom.toAlgebra
    letI : Algebra (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p) :=
      ((pullback.snd z f).stalkMap p).hom.toAlgebra
    ∀ [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk p)]
      [IsScalarTower R (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p)],
      Function.Bijective
        ((KaehlerDifferential.map R (Z.presheaf.stalk ((pullback.fst z f).base p))
              ((pullback z f).presheaf.stalk p) ((pullback z f).presheaf.stalk p)).restrictScalars
            ((pullback z f).presheaf.stalk p) ∘ₗ
          KaehlerDifferential.mapBaseChange R (X.presheaf.stalk ((pullback.snd z f).base p))
            ((pullback z f).presheaf.stalk p)) := by
  intro hTA hTB
  letI algA : Algebra (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk p) := ((pullback.fst z f).stalkMap p).hom.toAlgebra
  letI algB : Algebra (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p) := ((pullback.snd z f).stalkMap p).hom.toAlgebra
  obtain ⟨𝔔, h𝔔, e, he₁, he₂⟩ := AlgebraicGeometry.exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_stalk f z p halgZ halgX
  haveI : 𝔔.IsPrime := h𝔔

  letI algT : Algebra ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) ((pullback z f).presheaf.stalk p) :=
    (e.symm.toRingHom.comp (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) (Localization.AtPrime 𝔔))).toAlgebra
  let eT : Localization.AtPrime 𝔔 ≃ₐ[((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p)))] ((pullback z f).presheaf.stalk p) :=
    AlgEquiv.ofRingEquiv (f := e.symm) (fun _ => rfl)
  haveI : IsLocalization 𝔔.primeCompl ((pullback z f).presheaf.stalk p) :=
    IsLocalization.isLocalization_of_algEquiv 𝔔.primeCompl eT
  haveI : IsScalarTower (Z.presheaf.stalk ((pullback.fst z f).base p)) ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) ((pullback z f).presheaf.stalk p) :=
    IsScalarTower.of_algebraMap_eq (R := (Z.presheaf.stalk ((pullback.fst z f).base p))) (S := ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p)))) (A := ((pullback z f).presheaf.stalk p)) fun s => by
    show ((pullback.fst z f).stalkMap p).hom s =
      e.symm (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) (Localization.AtPrime 𝔔) (algebraMap (Z.presheaf.stalk ((pullback.fst z f).base p)) ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) s))
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← he₁,
      RingEquiv.symm_apply_apply]
  have hB : (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) ((pullback z f).presheaf.stalk p)).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := (Z.presheaf.stalk ((pullback.fst z f).base p))) (B := (X.presheaf.stalk ((pullback.snd z f).base p)))).toRingHom =
      algebraMap (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p) := by
    refine RingHom.ext fun t => ?_
    show e.symm (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base p)) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base p))) (Localization.AtPrime 𝔔) (Algebra.TensorProduct.includeRight t)) =
      ((pullback.snd z f).stalkMap p).hom t
    rw [Algebra.TensorProduct.includeRight_apply, ← he₂, RingEquiv.symm_apply_apply]
  haveI : IsLocalization (⊥ : Submonoid (Z.presheaf.stalk ((pullback.fst z f).base p))) (Z.presheaf.stalk ((pullback.fst z f).base p)) := IsLocalization.self (by simp)
  exact KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct R (Z.presheaf.stalk ((pullback.fst z f).base p)) (Z.presheaf.stalk ((pullback.fst z f).base p)) (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p)
    (⊥ : Submonoid (Z.presheaf.stalk ((pullback.fst z f).base p))) hB 𝔔.primeCompl
end S_AlgebraicGeometry_bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

theorem AlgebraicGeometry.bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback
    {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (p : ↥(pullback z f))
    [Algebra R (Z.presheaf.stalk ((pullback.fst z f).base p))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z f).base p) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z f).base p)))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base p))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base p) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base p)))))
    [Algebra R ((pullback z f).presheaf.stalk p)] :
    letI : Algebra (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk p) :=
      ((pullback.fst z f).stalkMap p).hom.toAlgebra
    letI : Algebra (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p) :=
      ((pullback.snd z f).stalkMap p).hom.toAlgebra
    ∀ [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z f).base p)) ((pullback z f).presheaf.stalk p)]
      [IsScalarTower R (X.presheaf.stalk ((pullback.snd z f).base p)) ((pullback z f).presheaf.stalk p)],
      Function.Bijective
        ((KaehlerDifferential.map R (Z.presheaf.stalk ((pullback.fst z f).base p))
              ((pullback z f).presheaf.stalk p) ((pullback z f).presheaf.stalk p)).restrictScalars
            ((pullback z f).presheaf.stalk p) ∘ₗ
          KaehlerDifferential.mapBaseChange R (X.presheaf.stalk ((pullback.snd z f).base p))
            ((pullback z f).presheaf.stalk p)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback.solution
end
section
namespace FermatProofs.GenericFibrePointMulChart

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)

    [Algebra R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))))))
    [Algebra R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)]
    (halgO : (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ (U₀.ι ≫ pullback.fst z f ≫ z) =
      Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))))
    [Algebra R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))]
    (halg₁ : T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)) ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))))))

    (K' F : Type u) [Field K'] [Algebra (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [IsFractionRing (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [Algebra R K'] [Algebra K K']
    [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [IsScalarTower R K K']
    [Field F] [Algebra ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F] [Algebra R F] [Algebra K F] [Algebra K' F] [Algebra (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F]
    [IsScalarTower R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F] [IsScalarTower R K F] [IsScalarTower K K' F] [IsScalarTower (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K' F]
    (hRO : (algebraMap (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η, hηU⟩).hom.comp
        ((pullback.fst z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom))
    [Algebra (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F] [IsScalarTower R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F]
    (hτF : (algebraMap (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η, hηU⟩).hom.comp
        ((pullback.snd z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom)) :
    (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
        ⟨Spec.map (CommRingCat.ofHom (algebraMap K' F)) ≫
            (NeronModelInfra.schemeHomOverComp
              (pointGenericFibre (K := K) (K' := K')
                (⟨Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)), halgZ⟩ :
                  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))))) z)) uK).1, by
          rw [Category.assoc, (NeronModelInfra.schemeHomOverComp _ uK).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]⟩
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨(U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩, halgO⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))) (U₀.ι ≫ pullback.fst z f ≫ z)))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U₀.ι ≫ pullback.fst z f ≫ z)
              ⟨U₀.ι ≫ pullback.snd z f, by rw [Category.assoc, ← pullback.condition]⟩) e))).1 =
      (NeronModelInfra.schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)), halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))))) T.f))
        T.e).1 := by

  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (U₀ : Scheme.{u}), x₀ = ⟨η, hηU⟩ := ⟨_, rfl⟩
  subst hx₀

  let Pη : Spec (CommRingCat.of F) ⟶ pullback (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) :=
    (pointGenericFibre (K := K) (K' := F)
      (⟨(U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩, halgO⟩ :
        SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))))
          (U₀.ι ≫ pullback.fst z f ≫ z))).1
  have hPη₁ : Pη ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F)) ≫
        (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ := pointGenericFibre_coe_comp_fst _
  have hPη₂ : Pη ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    pointGenericFibre_coe_comp_snd _
  have hPη₁' : ∀ {W : Scheme.{u}} (h : (U₀ : Scheme.{u}) ⟶ W), Pη ≫ pullback.fst _ _ ≫ h =
      Spec.map (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F)) ≫
        (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ h := fun h => by
    rw [← Category.assoc, hPη₁, Category.assoc]
  let mapU : pullback (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ⟶
      pullback (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) :=
    pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
      (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
      (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)

  have hO₁ : Spec.map (CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F)) ≫
      T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)) =
      Spec.map (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F)) ≫
        (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ τ₀.1 := by
    rw [hτF, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, CommRingCat.ofHom_hom,
      CommRingCat.ofHom_hom, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hv₂]
  have hOZ : Spec.map (CommRingCat.ofHom (algebraMap (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F)) ≫
      Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)) =
      Spec.map (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F)) ≫
        (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ U₀.ι ≫ pullback.fst z f := by
    rw [hRO, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, CommRingCat.ofHom_hom,
      CommRingCat.ofHom_hom, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk_assoc, hv₁]

  have h1 : Pη ≫ (NeronModelInfra.schemeHomOverComp
      (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
      (NeronModelInfra.schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)), halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))))) T.f))
        T.e).1 := by
    simp only [NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [pointGenericFibre_coe_comp_fst, Category.assoc]
      simp only [genericFibreRestrict, pullback.lift_fst]
      rw [← Category.assoc, hPη₁, hO₁, Category.assoc]
    · rw [pointGenericFibre_coe_comp_snd, Category.assoc]
      simp only [genericFibreRestrict, pullback.lift_snd]
      exact hPη₂

  have hψ : (Pη ≫ mapU) ≫ pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    simp only [Category.assoc, mapU, pullback.lift_snd, Category.comp_id, hPη₂]
  have nat := congrArg Subtype.val
    (LXK.mul_natural (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
      (Spec.map (CommRingCat.ofHom (algebraMap K F))) (Pη ≫ mapU) hψ
      (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
      (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f, pullback.condition.symm⟩) e))
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at nat

  have hA : GoodReductionJacobian.schemeHomOverComp (Pη ≫ mapU) hψ
      (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK) =
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K' F)) ≫
            (NeronModelInfra.schemeHomOverComp
              (pointGenericFibre (K := K) (K' := K')
                (⟨Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)), halgZ⟩ :
                  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))))) z)) uK).1, by
          rw [Category.assoc, (NeronModelInfra.schemeHomOverComp _ uK).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]⟩ := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, genericFibreRestrict, pullback.lift_fst, pointGenericFibre_coe_comp_fst]
      conv_rhs => rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
      rw [hOZ]
      simp only [mapU, pullback.lift_fst_assoc, Category.assoc, hPη₁']
    · simp only [Category.assoc, genericFibreRestrict, pullback.lift_snd, pointGenericFibre_coe_comp_snd]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
      simp only [mapU, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id, hPη₂]

  have hB : GoodReductionJacobian.schemeHomOverComp (Pη ≫ mapU) hψ
      (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f, pullback.condition.symm⟩) e) =
      NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨(U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩, halgO⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))) (U₀.ι ≫ pullback.fst z f ≫ z)))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U₀.ι ≫ pullback.fst z f ≫ z)
              ⟨U₀.ι ≫ pullback.snd z f, by rw [Category.assoc, ← pullback.condition]⟩) e) := by
    apply Subtype.ext
    simp only [GoodReductionJacobian.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe, Category.assoc]
    show Pη ≫ _ = Pη ≫ _
    congr 1
    simp only [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, genericFibreRestrict, pullback.lift_fst, mapU, pullback.lift_fst_assoc]
    · simp only [Category.assoc, genericFibreRestrict, pullback.lift_snd, mapU, pullback.lift_snd_assoc,
        Category.comp_id]
  rw [hA, hB] at nat

  rw [← nat, Category.assoc, ← hτ₀, h1]
end GenericFibrePointMulChart
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.mul_pointGenericFibre_eq_pointGenericFibre_comp_chart_of_genericFibreRestrict_comp_eq_mul
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)

    [Algebra R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))]
    (halgZ : Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)) ≫ z =
      Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))))))
    [Algebra R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)]
    (halgO : (U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩ ≫ (U₀.ι ≫ pullback.fst z f ≫ z) =
      Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))))
    [Algebra R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))]
    (halg₁ : T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)) ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))))))

    (K' F : Type u) [Field K'] [Algebra (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [IsFractionRing (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [Algebra R K'] [Algebra K K']
    [IsScalarTower R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K'] [IsScalarTower R K K']
    [Field F] [Algebra ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F] [Algebra R F] [Algebra K F] [Algebra K' F] [Algebra (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F]
    [IsScalarTower R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F] [IsScalarTower R K F] [IsScalarTower K K' F] [IsScalarTower (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) K' F]
    (hRO : (algebraMap (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η, hηU⟩).hom.comp
        ((pullback.fst z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom))
    [Algebra (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F] [IsScalarTower R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F]
    (hτF : (algebraMap (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩))) F) =
      (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) F).comp ((v.stalkMap ⟨η, hηU⟩).hom.comp
        ((pullback.snd z T.f).stalkMap (v.base ⟨η, hηU⟩)).hom)) :
    (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
        ⟨Spec.map (CommRingCat.ofHom (algebraMap K' F)) ≫
            (NeronModelInfra.schemeHomOverComp
              (pointGenericFibre (K := K) (K' := K')
                (⟨Z.fromSpecStalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)), halgZ⟩ :
                  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ((pullback.fst z T.f).base (v.base ⟨η, hηU⟩)))))) z)) uK).1, by
          rw [Category.assoc, (NeronModelInfra.schemeHomOverComp _ uK).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq]⟩
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨(U₀ : Scheme.{u}).fromSpecStalk ⟨η, hηU⟩, halgO⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)))) (U₀.ι ≫ pullback.fst z f ≫ z)))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U₀.ι ≫ pullback.fst z f ≫ z)
              ⟨U₀.ι ≫ pullback.snd z f, by rw [Category.assoc, ← pullback.condition]⟩) e))).1 =
      (NeronModelInfra.schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)), halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk ((pullback.snd z T.f).base (v.base ⟨η, hηU⟩)))))) T.f))
        T.e).1 := by p2m_exact_reverting @_root_.FermatProofs.GenericFibrePointMulChart.solution
end
section
namespace FermatProofs.MinimalComponentStalkHom

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (ξ : ↥X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : ↥X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ)
    [Algebra R (X.presheaf.stalk ξ)]
    (halgX : X.fromSpecStalk ξ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ))))
    (F : Type u) [Field F] [Algebra (X.presheaf.stalk ξ) F] [Algebra R F] [Algebra K F]
    [IsScalarTower R (X.presheaf.stalk ξ) F] [IsScalarTower R K F]
    (hinj : Function.Injective (algebraMap (X.presheaf.stalk ξ) F)) :
    ∃ (c : D.ι) (φ : ((D.C c).Y.presheaf.stalk (D.C c).y) →+* (X.presheaf.stalk ξ))
      (_ : (j c).1.base ⟨(D.C c).y, hyV c⟩ = ξ)
      (_ : Function.Bijective φ) (_ : IsLocalHom φ)
      (_ : letI := (D.C c).algebra; φ.comp (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)) = algebraMap R (X.presheaf.stalk ξ))
      (algF : Algebra (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : letI : Algebra ((D.C c).Y.presheaf.stalk (D.C c).y) F := ((algebraMap (X.presheaf.stalk ξ) F).comp φ).toAlgebra
           IsScalarTower ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : letI := (D.C c).algebraK; IsScalarTower K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F),
      letI := gK.sectionsAlgebra (D.C c).U
      letI := (D.C c).algebraU
      letI : Algebra Γ(XK, (D.C c).U) F :=
        ((algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F).comp (algebraMap Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))).toAlgebra
      Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, (D.C c).U) F)) ≫ (D.C c).hU.fromSpec =
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨X.fromSpecStalk ξ, halgX⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ)))) f))
          e).1 := by
  classical

  obtain ⟨c, v, hv⟩ := hcover ξ
  have h2 : (j c).1 ≫ f = (V c).ι ≫ (D.C c).f := (j c).2
  have hjf : ∀ w : ↥(V c), f.base ((j c).1.base w) = (D.C c).f.base ((V c).ι.base w) := by
    intro w
    have := congrArg (fun φ => φ.base w) h2
    simpa using this
  have hvspec : (D.C c).f.base ((V c).ι.base v) = IsLocalRing.closedPoint R := by
    rw [← hjf, hv, hξ]
  have hgen : (D.C c).y ⤳ (V c).ι.base v := D.hgen c _ hvspec
  set y0 : ↥(V c) := ⟨(D.C c).y, hyV c⟩ with hy0
  have hgenV : y0 ⤳ v := by
    rw [← Topology.IsInducing.subtypeVal.specializes_iff]
    exact hgen
  have hjy : (j c).1.base y0 ⤳ ξ := by
    rw [← hv]; exact hgenV.map (j c).1.base.hom.continuous
  have hjy0 : f.base ((j c).1.base y0) = IsLocalRing.closedPoint R := by
    rw [hjf]; exact (D.C c).hy
  have hξeq : (j c).1.base y0 = ξ := hξmax _ hjy hjy0
  subst hξeq

  haveI hιopen : IsOpenImmersion (V c).ι := inferInstance
  haveI hιI : IsIso ((V c).ι.stalkMap y0) := (IsOpenImmersion.iff_isIso_stalkMap.mp hιopen).2 y0
  haveI hjI : IsIso ((j c).1.stalkMap y0) := (IsOpenImmersion.iff_isIso_stalkMap.mp (hjopen c)).2 y0
  let eφm := ((V c).ι.stalkMap y0) ≫ inv ((j c).1.stalkMap y0)
  haveI : IsIso eφm := IsIso.comp_isIso' hιI inferInstance
  let φ : ((D.C c).Y.presheaf.stalk (D.C c).y) →+* (X.presheaf.stalk ((j c).1.base y0)) := eφm.hom
  have heφ : CommRingCat.ofHom φ = ((V c).ι.stalkMap y0) ≫ inv ((j c).1.stalkMap y0) := CommRingCat.ofHom_hom _
  have hφbij : Function.Bijective φ := (asIso eφm).commRingCatIsoToRingEquiv.bijective
  have hφloc : IsLocalHom φ := IsLocalHom.of_surjective φ hφbij.2

  have hA : Spec.map ((j c).1.stalkMap y0) ≫ X.fromSpecStalk ((j c).1.base y0) = (V c : Scheme.{u}).fromSpecStalk y0 ≫ (j c).1 :=
    Scheme.SpecMap_stalkMap_fromSpecStalk _
  have hB : Spec.map ((V c).ι.stalkMap y0) ≫ (D.C c).Y.fromSpecStalk (D.C c).y = (V c : Scheme.{u}).fromSpecStalk y0 ≫ (V c).ι :=
    Scheme.SpecMap_stalkMap_fromSpecStalk _
  have hSpecφ : Spec.map (CommRingCat.ofHom φ) ≫ (D.C c).Y.fromSpecStalk (D.C c).y ≫ (D.C c).f =
      X.fromSpecStalk ((j c).1.base y0) ≫ f := by
    have hA' : X.fromSpecStalk ((j c).1.base y0) = Spec.map (inv ((j c).1.stalkMap y0)) ≫ (V c : Scheme.{u}).fromSpecStalk y0 ≫ (j c).1 := by
      rw [← hA, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
    change Spec.map (((V c).ι.stalkMap y0) ≫ inv ((j c).1.stalkMap y0)) ≫ (D.C c).Y.fromSpecStalk (D.C c).y ≫ (D.C c).f =
      X.fromSpecStalk ((j c).1.base y0) ≫ f
    rw [hA', Category.assoc, Category.assoc, h2, Spec.map_comp, Category.assoc, ← Category.assoc (Spec.map ((V c).ι.stalkMap y0)), hB,
      Category.assoc]

  have hφR : (letI := (D.C c).algebra; φ.comp (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)) =
      algebraMap R (X.presheaf.stalk ((j c).1.base y0))) := by
    letI := (D.C c).algebra
    have key : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)))) =
        Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((j c).1.base y0)))) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← halgX, ← (D.C c).halg, ← hSpecφ]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective key)

  letI algRY : Algebra R ((D.C c).Y.presheaf.stalk (D.C c).y) := (D.C c).algebra
  letI algKF : Algebra K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) := (D.C c).algebraK
  haveI : IsScalarTower R K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) := (D.C c).isScalarTower
  haveI : IsDomain ((D.C c).Y.presheaf.stalk (D.C c).y) := (D.C c).isDomain
  letI algYF : Algebra ((D.C c).Y.presheaf.stalk (D.C c).y) F := ((algebraMap (X.presheaf.stalk ((j c).1.base y0)) F).comp φ).toAlgebra
  have hinjY : Function.Injective (algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) F) := hinj.comp hφbij.1
  let ψ : (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) →+* F := IsFractionRing.lift hinjY
  letI algF : Algebra (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F := ψ.toAlgebra
  haveI tower1 : IsScalarTower ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinjY x).symm
  have hY : algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) F = (algebraMap (X.presheaf.stalk ((j c).1.base y0)) F).comp φ := RingHom.algebraMap_toAlgebra _
  have hψalg : algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F = ψ := RingHom.algebraMap_toAlgebra ψ
  have hψY0 : ψ.comp (algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y))) = algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) F := by
    rw [← hψalg]; exact (IsScalarTower.algebraMap_eq ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F).symm
  have hψY : ψ.comp (algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y))) = (algebraMap (X.presheaf.stalk ((j c).1.base y0)) F).comp φ := hψY0.trans hY
  have hψK : ψ.comp (algebraMap K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y))) = algebraMap K F := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)), IsScalarTower.algebraMap_eq R ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)),
      ← RingHom.comp_assoc, hψY, RingHom.comp_assoc, hφR, ← IsScalarTower.algebraMap_eq R (X.presheaf.stalk ((j c).1.base y0)) F,
      ← IsScalarTower.algebraMap_eq R K F]
  have towerK : IsScalarTower K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F :=
    IsScalarTower.of_algebraMap_eq fun k => (RingHom.congr_fun hψK k).symm

  refine ⟨c, φ, rfl, hφbij, hφloc, hφR, algF, tower1, towerK, ?_⟩
  letI := gK.sectionsAlgebra (D.C c).U
  letI := (D.C c).algebraU

  let g0 : (X.presheaf.stalk ((j c).1.base y0)) →+* F := algebraMap (X.presheaf.stalk ((j c).1.base y0)) F
  let a : Spec (CommRingCat.of F) ⟶ (V c : Scheme.{u}) :=
    Spec.map (CommRingCat.ofHom g0) ≫ Spec.map (inv ((j c).1.stalkMap y0)) ≫ (V c : Scheme.{u}).fromSpecStalk y0
  have hA' : X.fromSpecStalk ((j c).1.base y0) = Spec.map (inv ((j c).1.stalkMap y0)) ≫ (V c : Scheme.{u}).fromSpecStalk y0 ≫ (j c).1 := by
    rw [← hA, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have haj : a ≫ (j c).1 = Spec.map (CommRingCat.ofHom g0) ≫ X.fromSpecStalk ((j c).1.base y0) := by
    simp only [a, Category.assoc, hA']
  have haι : a ≫ (V c).ι = Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))) ≫ (D.C c).Y.fromSpecStalk (D.C c).y := by
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hψY, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom g0) ≫ Spec.map (((V c).ι.stalkMap y0) ≫ inv ((j c).1.stalkMap y0)) ≫ (D.C c).Y.fromSpecStalk (D.C c).y
    rw [Spec.map_comp]
    simp only [Category.assoc]
    rw [hB]
  have hRF : Spec.map (CommRingCat.ofHom g0) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((j c).1.base y0)))) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ specGenericFibreInclusion R K := by
    rw [specGenericFibreInclusion_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq R (X.presheaf.stalk ((j c).1.base y0)) F, ← IsScalarTower.algebraMap_eq R K F]
  let pV : Spec (CommRingCat.of F) ⟶ pullback ((V c).ι ≫ (D.C c).f) (specGenericFibreInclusion R K) :=
    pullback.lift a (Spec.map (CommRingCat.ofHom (algebraMap K F))) (by
      have hw1 : a ≫ (V c).ι ≫ (D.C c).f = a ≫ (j c).1 ≫ f := by rw [h2]
      rw [hw1, ← Category.assoc a, haj, Category.assoc, halgX, hRF])

  have h5a : pV ≫ (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 =
      Spec.map (CommRingCat.ofHom ψ) ≫
        (pointGenericFibre (K := K) (K' := (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))
          (⟨(D.C c).Y.fromSpecStalk (D.C c).y, (D.C c).halg⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)))) (D.C c).f)).1 := by
    apply pullback.hom_ext
    · have l1 : (pV ≫ (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1) ≫
          pullback.fst (D.C c).f (specGenericFibreInclusion R K) = a ≫ (V c).ι := by
        rw [Category.assoc, genericFibreRestrict_coe_comp_fst, pullback.lift_fst_assoc]
      rw [l1]
      conv_rhs => rw [Category.assoc, pointGenericFibre_coe_comp_fst]
      exact haι
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.lift_snd, Category.assoc,
        pointGenericFibre_coe_comp_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψK]

  have h5b : pV ≫ (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 =
      (pointGenericFibre (K := K) (K' := F)
          (⟨X.fromSpecStalk ((j c).1.base y0), halgX⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((j c).1.base y0))))) f)).1 := by
    apply pullback.hom_ext
    · have l2 : (pV ≫ (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1) ≫
          pullback.fst f (specGenericFibreInclusion R K) = a ≫ (j c).1 := by
        rw [Category.assoc, genericFibreRestrict_coe_comp_fst, pullback.lift_fst_assoc]
      rw [l2, pointGenericFibre_coe_comp_fst]
      exact haj
    · rw [Category.assoc, genericFibreRestrict_coe_comp_snd, pullback.lift_snd, pointGenericFibre_coe_comp_snd]

  rw [NeronModelInfra.schemeHomOverComp_coe, ← h5b, Category.assoc, hjchart, ← Category.assoc, h5a, Category.assoc]
  change Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y))))) ≫ (D.C c).hU.fromSpec = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, (D.C c).hx, NeronModelInfra.schemeHomOverComp_coe]
end MinimalComponentStalkHom
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.MinimalComponentData.exists_ringHom_stalk_chart_comp_eq_pointGenericFibre_of_forall_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (D : MinimalComponentData R K gK d ω)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (ξ : ↥X) (hξ : f.base ξ = IsLocalRing.closedPoint R)
    (hξmax : ∀ y : ↥X, y ⤳ ξ → f.base y = IsLocalRing.closedPoint R → y = ξ)
    [Algebra R (X.presheaf.stalk ξ)]
    (halgX : X.fromSpecStalk ξ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ))))
    (F : Type u) [Field F] [Algebra (X.presheaf.stalk ξ) F] [Algebra R F] [Algebra K F]
    [IsScalarTower R (X.presheaf.stalk ξ) F] [IsScalarTower R K F]
    (hinj : Function.Injective (algebraMap (X.presheaf.stalk ξ) F)) :
    ∃ (c : D.ι) (φ : ((D.C c).Y.presheaf.stalk (D.C c).y) →+* (X.presheaf.stalk ξ))
      (_ : (j c).1.base ⟨(D.C c).y, hyV c⟩ = ξ)
      (_ : Function.Bijective φ) (_ : IsLocalHom φ)
      (_ : letI := (D.C c).algebra; φ.comp (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y)) = algebraMap R (X.presheaf.stalk ξ))
      (algF : Algebra (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : letI : Algebra ((D.C c).Y.presheaf.stalk (D.C c).y) F := ((algebraMap (X.presheaf.stalk ξ) F).comp φ).toAlgebra
           IsScalarTower ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F)
      (_ : letI := (D.C c).algebraK; IsScalarTower K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F),
      letI := gK.sectionsAlgebra (D.C c).U
      letI := (D.C c).algebraU
      letI : Algebra Γ(XK, (D.C c).U) F :=
        ((algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F).comp (algebraMap Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))).toAlgebra
      Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, (D.C c).U) F)) ≫ (D.C c).hU.fromSpec =
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨X.fromSpecStalk ξ, halgX⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ξ)))) f))
          e).1 := by p2m_exact_reverting @_root_.FermatProofs.MinimalComponentStalkHom.solution
end
section

namespace FermatProofs.MinimalStalkFormallySmooth
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

universe u

namespace G2Glue

theorem pointGenericFibre_comp_genericFibreRestrict
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (u : U ⟶ Spec (CommRingCat.of R))
    (q : U ⟶ X) (hq : q ≫ f = u) (η : U) (x : X)
    [Algebra R (U.presheaf.stalk η)]
    (halgU : U.fromSpecStalk η ≫ u = Spec.map (CommRingCat.ofHom (algebraMap R (U.presheaf.stalk η))))
    [Algebra R (X.presheaf.stalk x)]
    (halgX : X.fromSpecStalk x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x))))
    (F : Type u) [CommRing F] [Algebra (U.presheaf.stalk η) F] [Algebra (X.presheaf.stalk x) F]
    [Algebra R F] [Algebra K F] [IsScalarTower R (U.presheaf.stalk η) F]
    [IsScalarTower R (X.presheaf.stalk x) F] [IsScalarTower R K F]
    (hF : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) F)) ≫ X.fromSpecStalk x =
      Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk η) F)) ≫ U.fromSpecStalk η ≫ q) :
    (pointGenericFibre (K := K) (K' := F)
        (⟨U.fromSpecStalk η, halgU⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (U.presheaf.stalk η)))) u)).1 ≫
      (genericFibreRestrict R K f u ⟨q, hq⟩).1 =
    (pointGenericFibre (K := K) (K' := F)
        (⟨X.fromSpecStalk x, halgX⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x)))) f)).1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, pointGenericFibre_coe_comp_fst, hF]
    simp only [genericFibreRestrict, pullback.lift_fst]
    rw [← Category.assoc, pointGenericFibre_coe_comp_fst, Category.assoc]
  · rw [Category.assoc, pointGenericFibre_coe_comp_snd]
    simp only [genericFibreRestrict, pullback.lift_snd]
    rw [pointGenericFibre_coe_comp_snd]

end G2Glue

namespace T3Glue

theorem exists_affine_chart_of_point
    {K : Type u} [Field K] {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(gK.topDifferentials d, ⊤))
    (F : Type u) [Field F] [Algebra K F] (φ : Spec (CommRingCat.of F) ⟶ XK)
    (hφ : φ ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K F))) :
    ∃ (U'' : XK.Opens) (hU'' : IsAffineOpen U'') (algU'' : Algebra Γ(XK, U'') F)
      (_ : letI := gK.sectionsAlgebra U''; IsScalarTower K Γ(XK, U'') F)
      (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec = φ)
      (ωU'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
      gK.topToSections d U'' ωU'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω := by
  classical

  let pt : ↥(Spec (CommRingCat.of F)) := (default : PrimeSpectrum F)
  have hpt : ∀ q : ↥(Spec (CommRingCat.of F)), q = pt := fun q => Subsingleton.elim (α := PrimeSpectrum F) q pt
  obtain ⟨_, ⟨(U'' : XK.Opens), (hU'' : IsAffineOpen U''), rfl⟩, hxU, -⟩ :=
    XK.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (φ.base pt)) isOpen_univ

  have hrange : Set.range φ.base ⊆ Set.range U''.ι.base := by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι, hpt q]
    exact hxU
  have hl : IsOpenImmersion.lift U''.ι φ hrange ≫ U''.ι = φ := IsOpenImmersion.lift_fac _ _ _
  let ρ : Γ(XK, U'') ⟶ CommRingCat.of F := Spec.preimage (IsOpenImmersion.lift U''.ι φ hrange ≫ hU''.isoSpec.hom)
  have hρ : Spec.map ρ ≫ hU''.fromSpec = φ := by
    rw [Spec.map_preimage, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, hl]
  letI algU'' : Algebra Γ(XK, U'') F := ρ.hom.toAlgebra
  letI := gK.sectionsAlgebra U''

  have hK : CommRingCat.ofHom (algebraMap K F) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ U'' le_top) ≫ ρ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec gK (isAffineOpen_top _) hU'' le_top, reassoc_of% hρ, hφ]
  have htower : IsScalarTower K Γ(XK, U'') F :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hK)
  obtain ⟨ωU'', hω⟩ := (AlgebraicGeometry.Scheme.Hom.topToSections_bijective_of_isAffineOpen gK d hU'').2
    ((gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
  exact ⟨U'', hU'', algU'', htower, hρ, ωU'', hω⟩

end T3Glue

namespace T3Glue

theorem bijective_map_comp_mapBaseChange_stalk_of_isOpenImmersion
    {R : Type u} [CommRing R] {X Z U : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (z : Z ⟶ Spec (CommRingCat.of R))
    (ι : U ⟶ pullback z f) [IsOpenImmersion ι] (u : ↥U)
    (g : U ⟶ Z) (hg : g = ι ≫ pullback.fst z f) (ζ : ↥Z) (hζ : g.base u = ζ)
    [Algebra R (Z.presheaf.stalk ζ)]
    (halgZ : Z.fromSpecStalk ζ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ))))
    [Algebra R (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))]
    (halgX : X.fromSpecStalk ((pullback.snd z f).base (ι.base u)) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (ι.base u))))))
    (O₀ : Type u) [CommRing O₀] [Algebra R O₀] (φ : O₀ →+* (X.presheaf.stalk ((pullback.snd z f).base (ι.base u))))
    (hφ : Function.Bijective φ) (hφR : φ.comp (algebraMap R O₀) = algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (ι.base u))))
    [Algebra R (U.presheaf.stalk u)] [Algebra (Z.presheaf.stalk ζ) (U.presheaf.stalk u)] [Algebra O₀ (U.presheaf.stalk u)]
    (hA : ∀ a, algebraMap (Z.presheaf.stalk ζ) (U.presheaf.stalk u) a =
      (g.stalkMap u).hom ((Z.presheaf.stalkCongr (.of_eq hζ.symm)).hom a))
    (hB : ∀ b, algebraMap O₀ (U.presheaf.stalk u) b = ((ι ≫ pullback.snd z f).stalkMap u).hom (φ b))
    [IsScalarTower R (Z.presheaf.stalk ζ) (U.presheaf.stalk u)] [IsScalarTower R O₀ (U.presheaf.stalk u)] :
    Function.Bijective
      ((KaehlerDifferential.map R (Z.presheaf.stalk ζ) (U.presheaf.stalk u) (U.presheaf.stalk u)).restrictScalars (U.presheaf.stalk u) ∘ₗ
        KaehlerDifferential.mapBaseChange R O₀ (U.presheaf.stalk u)) := by
  subst hζ
  subst hg
  have hpt : (ι ≫ pullback.fst z f).base u = (pullback.fst z f).base (ι.base u) := rfl

  have hA' : ∀ a, algebraMap (Z.presheaf.stalk ((ι ≫ pullback.fst z f).base u)) (U.presheaf.stalk u) a =
      (ι.stalkMap u).hom (((pullback.fst z f).stalkMap (ι.base u)).hom a) := by
    intro a
    rw [hA, Scheme.Hom.stalkMap_comp]
    simp [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hB' : ∀ b, algebraMap O₀ (U.presheaf.stalk u) b =
      (ι.stalkMap u).hom (((pullback.snd z f).stalkMap (ι.base u)).hom (φ b)) := by
    intro b
    rw [hB, Scheme.Hom.stalkMap_comp]
    rfl

  letI instZ : Algebra R (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) := ‹Algebra R (Z.presheaf.stalk ((ι ≫ pullback.fst z f).base u))›
  letI instZO : Algebra (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) (U.presheaf.stalk u) := ‹Algebra (Z.presheaf.stalk ((ι ≫ pullback.fst z f).base u)) (U.presheaf.stalk u)›
  haveI : IsScalarTower R (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) (U.presheaf.stalk u) := ‹IsScalarTower R (Z.presheaf.stalk ((ι ≫ pullback.fst z f).base u)) (U.presheaf.stalk u)›
  obtain ⟨𝔔, h𝔔, e, he₁, he₂⟩ := AlgebraicGeometry.exists_ringEquiv_stalk_pullback_localization_tensorProduct_stalk_stalk f z (ι.base u) halgZ halgX
  haveI : 𝔔.IsPrime := h𝔔

  let ιu : ((pullback z f).presheaf.stalk (ι.base u)) ≃+* (U.presheaf.stalk u) := (asIso (ι.stalkMap u)).commRingCatIsoToRingEquiv
  have hιu : ∀ s, ιu s = (ι.stalkMap u).hom s := fun _ => rfl
  let eO : (U.presheaf.stalk u) ≃+* Localization.AtPrime 𝔔 := ιu.symm.trans e
  letI algT : Algebra ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (U.presheaf.stalk u) :=
    (eO.symm.toRingHom.comp (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (Localization.AtPrime 𝔔))).toAlgebra
  have halgT : ∀ t, algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (U.presheaf.stalk u) t = ιu (e.symm (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (Localization.AtPrime 𝔔) t)) :=
    fun _ => rfl
  let eT : Localization.AtPrime 𝔔 ≃ₐ[((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u))))] (U.presheaf.stalk u) := AlgEquiv.ofRingEquiv (f := eO.symm) (fun _ => rfl)
  haveI hlocT : IsLocalization 𝔔.primeCompl (U.presheaf.stalk u) := IsLocalization.isLocalization_of_algEquiv 𝔔.primeCompl eT

  let φₐ : O₀ ≃ₐ[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u))) :=
    AlgEquiv.ofBijective { toRingHom := φ, commutes' := fun r => RingHom.congr_fun hφR r } hφ
  have hφₐ : ∀ b, φₐ b = φ b := fun _ => rfl
  let Ψ : ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀) ≃ₐ[R] ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) := Algebra.TensorProduct.congr AlgEquiv.refl φₐ
  have hΨ : ∀ (a : (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))) (b : O₀), Ψ (a ⊗ₜ[R] b) = a ⊗ₜ[R] φ b := fun a b => by
    show Algebra.TensorProduct.map (AlgEquiv.refl : (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ≃ₐ[R] (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))).toAlgHom φₐ.toAlgHom (a ⊗ₜ[R] b) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  letI algT₀ : Algebra ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀) (U.presheaf.stalk u) :=
    ((algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (U.presheaf.stalk u)).comp (Ψ.symm.toRingEquiv).symm.toRingHom).toAlgebra
  haveI hloc₀ : IsLocalization (𝔔.primeCompl.map (Ψ.symm.toRingEquiv : ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) ≃* ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀))) (U.presheaf.stalk u) :=
    IsLocalization.isLocalization_of_base_ringEquiv 𝔔.primeCompl (U.presheaf.stalk u) Ψ.symm.toRingEquiv
  have halgT₀ : ∀ t, algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀) (U.presheaf.stalk u) t = algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (U.presheaf.stalk u) (Ψ t) := by
    intro t
    show algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) (U.presheaf.stalk u) ((Ψ.symm.toRingEquiv).symm t) = _
    simp

  haveI : IsScalarTower (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀) (U.presheaf.stalk u) :=
    IsScalarTower.of_algebraMap_eq (R := (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))) (S := ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀)) (A := (U.presheaf.stalk u)) fun a => by
      rw [halgT₀, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hΨ, map_one,
        halgT, ← he₁, RingEquiv.symm_apply_apply, hιu]
      exact hA' a
  have hBT : (algebraMap ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀) (U.presheaf.stalk u)).comp
      (Algebra.TensorProduct.includeRight (R := R) (A := (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))) (B := O₀)).toRingHom =
      algebraMap O₀ (U.presheaf.stalk u) := by
    refine RingHom.ext fun b => ?_
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply,
      halgT₀, hΨ, halgT, ← he₂, RingEquiv.symm_apply_apply, hιu, hB']
  haveI : IsLocalization (⊥ : Submonoid (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))) (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) := IsLocalization.self (by simp)
  exact KaehlerDifferential.bijective_map_comp_mapBaseChange_of_isLocalization_tensorProduct R (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) O₀ (U.presheaf.stalk u)
    (⊥ : Submonoid (Z.presheaf.stalk ((pullback.fst z f).base (ι.base u)))) hBT (𝔔.primeCompl.map (Ψ.symm.toRingEquiv : ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] (X.presheaf.stalk ((pullback.snd z f).base (ι.base u)))) ≃* ((Z.presheaf.stalk ((pullback.fst z f).base (ι.base u))) ⊗[R] O₀)))

end T3Glue

theorem topFormMap_comp_topFormMap_self (K K' B F : Type u) [Field K] [Field K'] [Algebra K K'] [CommRing B] [Algebra K B] [Field F]
    [Algebra B F] [Algebra K F] [Algebra K' F] [IsScalarTower K B F] [IsScalarTower K K' F]
    (d : ℕ) (ω : ⋀[B]^d (Ω[B⁄K])) :
    TopFormOrder.topFormMap K K' F F d (TopFormOrder.topFormMap K K B F d ω) = TopFormOrder.topFormMap K K' B F d ω := by
  rw [NeronModelInfra.TopFormOrder.topFormMap_topFormMap K K K' B F F d ω]

theorem topFormMap_comp_topFormMap_tower (K K' B E F : Type u) [Field K] [Field K'] [Algebra K K'] [CommRing B] [Algebra K B] [Field E] [Field F]
    [Algebra B E] [Algebra E F] [Algebra B F] [IsScalarTower B E F]
    [Algebra K E] [IsScalarTower K B E] [Algebra K F] [Algebra K' F] [IsScalarTower K E F] [IsScalarTower K K' F]
    [IsScalarTower K B F]
    (d : ℕ) (ω : ⋀[B]^d (Ω[B⁄K])) :
    TopFormOrder.topFormMap K K' E F d (TopFormOrder.topFormMap K K B E d ω) = TopFormOrder.topFormMap K K' B F d ω := by
  rw [NeronModelInfra.TopFormOrder.topFormMap_topFormMap K K K' B E F d ω]

theorem stalkAlgebraMap_comp' {R : Type u} [CommRing R] {X Y : Scheme.{u}} (g : X ⟶ Y)
    (f : Y ⟶ Spec (CommRingCat.of R)) (x : X) :
    (g.stalkMap x).hom.comp (stalkAlgebraMap f (g.base x)) = stalkAlgebraMap (g ≫ f) x := by
  ext r
  simp only [RingHom.comp_apply, stalkAlgebraMap_apply, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  erw [Scheme.Hom.germ_stalkMap_apply]
  rfl

namespace C7Glue

theorem injective_of_map_irreducible_ne_zero {A B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] (f : A →+* B) (ϖ : A) (hϖ : Irreducible ϖ) (h : f ϖ ≠ 0) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr (fun a ha => ?_)
  by_contra ha0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  rw [map_mul, map_pow] at ha
  exact pow_ne_zero n h ((IsUnit.map f u.isUnit).mul_right_eq_zero.mp ha)

theorem map_uniformizer_ne_zero {A B : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] (f : A →+* B) (ϖ : A)
    (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ})
    (h : Ideal.map f (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal B) : f ϖ ≠ 0 := by
  intro h0
  rw [hϖ, Ideal.map_span, Set.image_singleton, h0, Ideal.span_singleton_eq_bot.mpr rfl] at h
  exact IsDiscreteValuationRing.not_a_field B h.symm

theorem maximalIdeal_eq_span_map {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (f : A →+* B) (ϖ : A) (hϖ : IsLocalRing.maximalIdeal A = Ideal.span {ϖ})
    (h : Ideal.map f (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal B) :
    IsLocalRing.maximalIdeal B = Ideal.span {f ϖ} := by
  rw [← h, hϖ, Ideal.map_span, Set.image_singleton]

end C7Glue

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1280000 in
theorem solution    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hωframe : Scheme.Modules.IsFrameOn ω ⊤)
    (hleft : (∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) gK)
        (U' U'' : XK.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(XK, U') F] [Algebra Γ(XK, U'') F],
        letI := gK.sectionsAlgebra U'; letI := gK.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(XK, U') F] [IsScalarTower K Γ(XK, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(XK, U')]^d (gK.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
          gK.topToSections d U' ω' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          gK.topToSections d U'' ω'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(XK, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(XK, U') F d ω'))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (hgen : T.y ⤳ τ₀.1.base ⟨η, hηU⟩) :
    (∃ c : D.ι, T.n = (D.C c).n) ∧
      letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := by
  classical

  haveI : Smooth (pullback.fst z f) := inferInstance
  let ηU : ↥U₀ := ⟨η, hηU⟩
  let η' : ↥(pullback z T.f) := v.base ηU
  let ζ₀ : ↥Z := (pullback.fst z T.f).base η'
  have hζ₀ : (U₀.ι ≫ pullback.fst z f).base ηU = ζ₀ := by
    show (U₀.ι ≫ pullback.fst z f).base ηU = (v ≫ pullback.fst z T.f).base ηU
    rw [hv₁]
  letI algR'O' : Algebra (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η') :=
    ((pullback.fst z T.f).stalkMap η').hom.toAlgebra
  letI algO'O : Algebra ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) :=
    (v.stalkMap ηU).hom.toAlgebra
  letI algR'O : Algebra (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) :=
    ((v.stalkMap ηU).hom.comp ((pullback.fst z T.f).stalkMap η').hom).toAlgebra
  haveI : IsScalarTower (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η')
      ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have hFS : Algebra.FormallySmooth (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := by
    haveI : Smooth (v ≫ pullback.fst z T.f) := by rw [hv₁]; infer_instance
    have hmem : ηU ∈ (v ≫ pullback.fst z T.f).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    have hfs : ((v ≫ pullback.fst z T.f).stalkMap ηU).hom.FormallySmooth := (Scheme.Hom.mem_smoothLocus).mp hmem
    rw [Scheme.Hom.stalkMap_comp] at hfs
    exact hfs

  have hmain : (∃ c : D.ι, T.n = (D.C c).n) ∧
      Function.Bijective (KaehlerDifferential.mapBaseChange (Z.presheaf.stalk ζ₀)
        ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU)) := by

    let y₁ : ↥T.Y := (pullback.snd z T.f).base η'
    have hy₁ : τ₀.1.base ηU = y₁ := by
      show τ₀.1.base ηU = (v ≫ pullback.snd z T.f).base ηU
      rw [hv₂]
    have hgen₁ : T.y ⤳ y₁ := hy₁ ▸ hgen
    have hmaxU : ∀ y : ↥U₀, y ⤳ ηU → (U₀.ι ≫ pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = ηU := by
      intro y hy hsp
      apply Subtype.ext
      exact hmax (U₀.ι.base y) (hy.map U₀.ι.base.hom.continuous) hsp
    have e₁ : v ≫ pullback.snd z T.f ≫ T.f = U₀.ι ≫ pullback.fst z f ≫ z := by
      rw [← pullback.condition, ← Category.assoc, hv₁, Category.assoc]
    have e₂ : (U₀.ι ≫ pullback.snd z f) ≫ f = U₀.ι ≫ pullback.fst z f ≫ z := by
      rw [Category.assoc, ← pullback.condition]
    have e₃ : (v ≫ pullback.fst z T.f) ≫ z = U₀.ι ≫ pullback.fst z f ≫ z := by
      rw [hv₁, Category.assoc]
    have hηsp : (U₀.ι ≫ pullback.fst z f ≫ z).base ηU = IsLocalRing.closedPoint R := hη
    have hy₁sp : T.f.base y₁ = IsLocalRing.closedPoint R := by
      have h := congrArg (fun φ => φ.base ηU) e₁
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h
      rw [← hηsp]; exact h
    have hξsp : f.base ((pullback.snd z f).base (U₀.ι.base ηU)) = IsLocalRing.closedPoint R := by
      have h := congrArg (fun φ => φ.base ηU) e₂
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h
      rw [← hηsp]; exact h
    have hζ₀sp : z.base ζ₀ = IsLocalRing.closedPoint R := by
      have h := congrArg (fun φ => φ.base ηU) e₃
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h
      rw [← hηsp]; exact h
    have hξmax : ∀ y : ↥X, y ⤳ ((pullback.snd z f).base (U₀.ι.base ηU)) → f.base y = IsLocalRing.closedPoint R → y = ((pullback.snd z f).base (U₀.ι.base ηU)) := by
      intro y hy hysp
      have hy2 : y ⤳ (U₀.ι ≫ pullback.snd z f).base ηU := hy
      obtain ⟨y', hy', rfl⟩ := Flat.generalizingMap (U₀.ι ≫ pullback.snd z f) hy2
      have hsp' : (U₀.ι ≫ pullback.fst z f ≫ z).base y' = IsLocalRing.closedPoint R := by
        rw [← e₂, Scheme.Hom.comp_apply]; exact hysp
      rw [hmaxU y' hy' hsp']
      rfl
    have hζ₀max : ∀ y : ↥Z, y ⤳ ζ₀ → z.base y = IsLocalRing.closedPoint R → y = ζ₀ := by
      intro y hy hysp
      have hy2 : y ⤳ (U₀.ι ≫ pullback.fst z f).base ηU := by rw [hζ₀]; exact hy
      obtain ⟨y', hy', rfl⟩ := Flat.generalizingMap (U₀.ι ≫ pullback.fst z f) hy2
      have hsp' : (U₀.ι ≫ pullback.fst z f ≫ z).base y' = IsLocalRing.closedPoint R := by
        rw [← Category.assoc, Scheme.Hom.comp_apply]; exact hysp
      rw [hmaxU y' hy' hsp']
      exact hζ₀

    letI algRR' : Algebra R (Z.presheaf.stalk ζ₀) := stalkAlgebra z ζ₀
    have halgZ : Z.fromSpecStalk ζ₀ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap R (Z.presheaf.stalk ζ₀))) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra z ζ₀
    letI algRO' : Algebra R ((pullback z T.f).presheaf.stalk η') := ((algebraMap (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η')).comp (algebraMap R (Z.presheaf.stalk ζ₀))).toAlgebra
    letI algRO : Algebra R ((U₀ : Scheme.{u}).presheaf.stalk ηU) := ((algebraMap (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)).comp (algebraMap R (Z.presheaf.stalk ζ₀))).toAlgebra
    haveI : IsScalarTower R (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower R (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower R ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have halgO : (U₀ : Scheme.{u}).fromSpecStalk ηU ≫ (U₀.ι ≫ pullback.fst z f ≫ z) =
        Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU))) := by
      have hmap : algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU) = stalkAlgebraMap (U₀.ι ≫ pullback.fst z f ≫ z) ηU := by
        show ((v.stalkMap ηU).hom.comp ((pullback.fst z T.f).stalkMap η').hom).comp (stalkAlgebraMap z ζ₀) = _
        rw [RingHom.comp_assoc, stalkAlgebraMap_comp', stalkAlgebraMap_comp', ← Category.assoc, hv₁, Category.assoc]
      rw [hmap]
      exact fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (U₀.ι ≫ pullback.fst z f ≫ z) ηU
    letI algRO₁ : Algebra R (T.Y.presheaf.stalk y₁) := stalkAlgebra T.f y₁
    have halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra T.f y₁
    letI algO₁O' : Algebra (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η') := ((pullback.snd z T.f).stalkMap η').hom.toAlgebra
    haveI : IsScalarTower R (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η') := IsScalarTower.of_algebraMap_eq (fun r => by
      show ((pullback.fst z T.f).stalkMap η').hom (stalkAlgebraMap z ζ₀ r) =
        ((pullback.snd z T.f).stalkMap η').hom (stalkAlgebraMap T.f y₁ r)
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, stalkAlgebraMap_comp', stalkAlgebraMap_comp', pullback.condition])
    letI algO₁O : Algebra (T.Y.presheaf.stalk y₁) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := ((algebraMap ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU)).comp (algebraMap (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η'))).toAlgebra
    haveI : IsScalarTower (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower R (T.Y.presheaf.stalk y₁) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun x => by
      show _ = algebraMap ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) (algebraMap (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η') (algebraMap R (T.Y.presheaf.stalk y₁) x))
      rw [← IsScalarTower.algebraMap_apply R (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η'), ← IsScalarTower.algebraMap_apply R ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU)])

    letI algRX : Algebra R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) := stalkAlgebra f ((pullback.snd z f).base (U₀.ι.base ηU))
    have halgX : X.fromSpecStalk ((pullback.snd z f).base (U₀.ι.base ηU)) ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))))) :=
      fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f ((pullback.snd z f).base (U₀.ι.base ηU))
    letI algXO : Algebra (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := ((U₀.ι ≫ pullback.snd z f).stalkMap ηU).hom.toAlgebra
    have hpin1 : ((v.stalkMap ηU).hom.comp ((pullback.fst z T.f).stalkMap η').hom).comp (stalkAlgebraMap z ζ₀) =
        stalkAlgebraMap (U₀.ι ≫ pullback.fst z f ≫ z) ηU := by
      rw [RingHom.comp_assoc, stalkAlgebraMap_comp', stalkAlgebraMap_comp', ← Category.assoc, hv₁, Category.assoc]
    have hpin2 : ((U₀.ι ≫ pullback.snd z f).stalkMap ηU).hom.comp (stalkAlgebraMap f ((pullback.snd z f).base (U₀.ι.base ηU))) =
        stalkAlgebraMap (U₀.ι ≫ pullback.fst z f ≫ z) ηU := by
      have h := stalkAlgebraMap_comp' (U₀.ι ≫ pullback.snd z f) f ηU
      rw [Category.assoc, ← pullback.condition] at h
      exact h
    haveI : IsScalarTower R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun r =>
      (RingHom.congr_fun hpin1 r).trans (RingHom.congr_fun hpin2 r).symm)

    obtain ⟨hdomO, hdomO', hfrac⟩ :=
      NeronModelInfra.isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift
        K LXK d ω X f e Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂
    haveI := hdomO; haveI := hdomO'
    obtain ⟨hdomO2, hdvrO, hlocO, hidxO⟩ :=
      NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes (U₀.ι ≫ pullback.fst z f ≫ z) ηU
        (by simpa using hη) hmaxU halgO
    haveI := hdvrO; haveI := hlocO
    obtain ⟨hdomR', hdvrR', hlocR', hidxR'⟩ :=
      NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes z ζ₀ hζ₀sp hζ₀max halgZ
    haveI := hdomR'; haveI := hdvrR'; haveI := hlocR'
    haveI : IsLocalHom (algebraMap (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) :=
      RingHom.isLocalHom_comp (v.stalkMap ηU).hom ((pullback.fst z T.f).stalkMap η').hom
    have hO : Ideal.map (algebraMap (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) (IsLocalRing.maximalIdeal _) = IsLocalRing.maximalIdeal _ := by
      rw [← hidxR'.map_maximalIdeal, Ideal.map_map]
      exact hidxO.map_maximalIdeal

    obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖirr
    have hϖO : algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU) ϖ ≠ 0 := C7Glue.map_uniformizer_ne_zero _ ϖ hϖ hidxO.map_maximalIdeal
    have hϖR' : algebraMap R (Z.presheaf.stalk ζ₀) ϖ ≠ 0 := C7Glue.map_uniformizer_ne_zero _ ϖ hϖ hidxR'.map_maximalIdeal
    have hinjRO : Function.Injective (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU)) :=
      C7Glue.injective_of_map_irreducible_ne_zero _ ϖ hϖirr hϖO
    have hinjRR' : Function.Injective (algebraMap R (Z.presheaf.stalk ζ₀)) :=
      C7Glue.injective_of_map_irreducible_ne_zero _ ϖ hϖirr hϖR'
    have hinjR'O : Function.Injective (algebraMap (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) :=
      C7Glue.injective_of_map_irreducible_ne_zero _ (algebraMap R (Z.presheaf.stalk ζ₀) ϖ)
        ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
          (C7Glue.maximalIdeal_eq_span_map _ ϖ hϖ hidxR'.map_maximalIdeal))
        (by rw [← IsScalarTower.algebraMap_apply R (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)]; exact hϖO)
    have hinjXO : Function.Injective (algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) := by
      obtain ⟨hdomX, hdvrX, hlocX, hidxX⟩ :=
        NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes f ((pullback.snd z f).base (U₀.ι.base ηU)) hξsp hξmax halgX
      haveI := hdomX; haveI := hdvrX
      exact C7Glue.injective_of_map_irreducible_ne_zero _ (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ϖ)
        ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
          (C7Glue.maximalIdeal_eq_span_map _ ϖ hϖ hidxX.map_maximalIdeal))
        (by rw [← IsScalarTower.algebraMap_apply R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU)]; exact hϖO)
    let F := FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ηU)
    haveI : IsScalarTower (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η') F := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, IsScalarTower.algebraMap_apply (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F,
        ← IsScalarTower.algebraMap_apply (Z.presheaf.stalk ζ₀) ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : IsScalarTower R (Z.presheaf.stalk ζ₀) F := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, IsScalarTower.algebraMap_apply R ((U₀ : Scheme.{u}).presheaf.stalk ηU) F,
        ← IsScalarTower.algebraMap_apply R (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : IsScalarTower R (T.Y.presheaf.stalk y₁) F := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply (T.Y.presheaf.stalk y₁) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, IsScalarTower.algebraMap_apply R ((U₀ : Scheme.{u}).presheaf.stalk ηU) F,
        ← IsScalarTower.algebraMap_apply R (T.Y.presheaf.stalk y₁) ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : IsScalarTower R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) F := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, IsScalarTower.algebraMap_apply R ((U₀ : Scheme.{u}).presheaf.stalk ηU) F,
        ← IsScalarTower.algebraMap_apply R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).mpr (by
      rw [IsScalarTower.algebraMap_eq R ((U₀ : Scheme.{u}).presheaf.stalk ηU) F]; exact (IsFractionRing.injective ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp hinjRO)
    letI algKF : Algebra K F := (IsFractionRing.lift (g := algebraMap R F) (FaithfulSMul.algebraMap_injective R F)).toAlgebra
    haveI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun x =>
      (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R F) x).symm)
    let K' := FractionRing (Z.presheaf.stalk ζ₀)
    haveI : FaithfulSMul R K' := (faithfulSMul_iff_algebraMap_injective R K').mpr (by
      rw [IsScalarTower.algebraMap_eq R (Z.presheaf.stalk ζ₀) K']; exact (IsFractionRing.injective (Z.presheaf.stalk ζ₀) K').comp hinjRR')
    letI algKK' : Algebra K K' := (IsFractionRing.lift (g := algebraMap R K') (FaithfulSMul.algebraMap_injective R K')).toAlgebra
    haveI : IsScalarTower R K K' := IsScalarTower.of_algebraMap_eq (fun x =>
      (IsFractionRing.lift_algebraMap (FaithfulSMul.algebraMap_injective R K') x).symm)
    haveI : FaithfulSMul (Z.presheaf.stalk ζ₀) F := (faithfulSMul_iff_algebraMap_injective (Z.presheaf.stalk ζ₀) F).mpr (by
      rw [IsScalarTower.algebraMap_eq (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F]; exact (IsFractionRing.injective ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp hinjR'O)
    letI algK'F : Algebra K' F := FractionRing.liftAlgebra (Z.presheaf.stalk ζ₀) F
    haveI : IsScalarTower (Z.presheaf.stalk ζ₀) K' F := FractionRing.isScalarTower_liftAlgebra (Z.presheaf.stalk ζ₀) F
    haveI : IsScalarTower R K' F := IsScalarTower.of_algebraMap_eq (fun r => by
      rw [IsScalarTower.algebraMap_apply R (Z.presheaf.stalk ζ₀) K' r, ← IsScalarTower.algebraMap_apply (Z.presheaf.stalk ζ₀) K' F,
        ← IsScalarTower.algebraMap_apply R (Z.presheaf.stalk ζ₀) F])
    haveI : IsScalarTower K K' F := IsScalarTower.of_algebraMap_eq (fun x => by
      have h : (algebraMap K' F).comp (algebraMap K K') = algebraMap K F :=
        IsLocalization.ringHom_ext (nonZeroDivisors R) (by
          ext r
          simp only [RingHom.comp_apply]
          rw [← IsScalarTower.algebraMap_apply R K K', ← IsScalarTower.algebraMap_apply R K' F,
            ← IsScalarTower.algebraMap_apply R K F])
      exact (RingHom.congr_fun h x).symm)

    have hbc' := AlgebraicGeometry.bijective_kaehlerDifferential_map_comp_mapBaseChange_stalk_pullback T.f z η' halgZ halg₁
    have hRO : algebraMap (Z.presheaf.stalk ζ₀) F = (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp ((v.stalkMap ηU).hom.comp ((pullback.fst z T.f).stalkMap η').hom) := by
      rw [IsScalarTower.algebraMap_eq (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F]; rfl
    have hτF : algebraMap (T.Y.presheaf.stalk y₁) F = (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp ((v.stalkMap ηU).hom.comp ((pullback.snd z T.f).stalkMap η').hom) := by
      rw [IsScalarTower.algebraMap_eq (T.Y.presheaf.stalk y₁) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F]; rfl
    have htrans := NeronModelInfra.mul_pointGenericFibre_eq_pointGenericFibre_comp_chart_of_genericFibreRestrict_comp_eq_mul K LXK d ω X f e Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂ halgZ halgO halg₁ K' F hRO hτF

    obtain ⟨U'', hU'', algU'', hKU'', hx'', ωU'', hωU''⟩ : ∃ (U'' : XK.Opens) (hU'' : IsAffineOpen U'')
        (algU'' : Algebra Γ(XK, U'') F) (_ : letI := gK.sectionsAlgebra U''; IsScalarTower K Γ(XK, U'') F)
        (_ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (NeronModelInfra.schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
            T.e).1)
        (ωU'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
        gK.topToSections d U'' ωU'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω := by
      exact T3Glue.exists_affine_chart_of_point gK d ω F _
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
          T.e).2
    obtain ⟨b₁, w₁, hread⟩ :=
      NeronModelInfra.ComponentReading.exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
        ϖ hϖ K hωframe T y₁ hy₁sp hgen₁ halg₁ F U'' hU'' hKU'' hx'' ωU'' hωU''

    obtain ⟨c, φ, hc, hφbij, hφloc, hφR, algF₀F, hTowO₀, hKatzTypeScalarEndomorphism, hxX⟩ :=
      NeronModelInfra.MinimalComponentData.exists_ringHom_stalk_chart_comp_eq_pointGenericFibre_of_forall_specializes K d ω D X f e V j hyV hVK hjopen hjchart hcover ((pullback.snd z f).base (U₀.ι.base ηU)) hξsp hξmax halgX F
        (by rw [IsScalarTower.algebraMap_eq (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F]; exact (IsFractionRing.injective ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp hinjXO)
    letI := (D.C c).algebra
    letI := (D.C c).algebraK
    haveI := (D.C c).isScalarTower
    letI := algF₀F
    letI algO₀O : Algebra ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := ((algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU)).comp φ).toAlgebra
    haveI : IsScalarTower ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F := IsScalarTower.of_algebraMap_eq (fun x => by
      have h := @IsScalarTower.algebraMap_apply ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F _ _ _ _ _ (((algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) F).comp φ).toAlgebra) hTowO₀ x
      rw [← h, IsScalarTower.algebraMap_apply ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F x]
      show _ = (algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) F) (φ x)
      rw [IsScalarTower.algebraMap_apply (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F (φ x)]
      rfl)
    haveI : IsScalarTower R ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU) := IsScalarTower.of_algebraMap_eq (fun r => by
      show algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU) r = algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU) (φ (algebraMap R ((D.C c).Y.presheaf.stalk (D.C c).y) r))
      rw [← RingHom.comp_apply φ, hφR, ← IsScalarTower.algebraMap_apply R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : IsScalarTower R ((D.C c).Y.presheaf.stalk (D.C c).y) F := IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, IsScalarTower.algebraMap_apply R ((U₀ : Scheme.{u}).presheaf.stalk ηU) F,
        ← IsScalarTower.algebraMap_apply R ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU)])
    haveI : IsLocalHom (algebraMap ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) :=
      @RingHom.isLocalHom_comp _ _ _ _ _ _ ((U₀.ι ≫ pullback.snd z f).stalkMap ηU).hom φ inferInstance hφloc
    haveI : IsScalarTower K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F := hKatzTypeScalarEndomorphism
    obtain ⟨hdomO₀, hdvrO₀, hlocO₀, hidxO₀⟩ :=
      NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes (D.C c).f (D.C c).y (D.C c).hy
        (D.C c).hmax (D.C c).halg
    haveI := hlocO₀

    have hbc : Function.Bijective
        ((KaehlerDifferential.map R (Z.presheaf.stalk ζ₀) ((U₀ : Scheme.{u}).presheaf.stalk ηU) ((U₀ : Scheme.{u}).presheaf.stalk ηU)).restrictScalars ((U₀ : Scheme.{u}).presheaf.stalk ηU) ∘ₗ
          KaehlerDifferential.mapBaseChange R ((D.C c).Y.presheaf.stalk (D.C c).y) ((U₀ : Scheme.{u}).presheaf.stalk ηU)) := by
      exact T3Glue.bijective_map_comp_mapBaseChange_stalk_of_isOpenImmersion f z U₀.ι ηU
        (v ≫ pullback.fst z T.f) hv₁ ζ₀ rfl halgZ halgX ((D.C c).Y.presheaf.stalk (D.C c).y) φ hφbij hφR
        (fun a => by
          rw [Scheme.Hom.stalkMap_comp]
          simp [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl]
          rfl)
        (fun b => rfl)

    letI := gK.sectionsAlgebra (D.C c).U
    letI := (D.C c).algebraU
    letI algUcF : Algebra Γ(XK, (D.C c).U) F := ((algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F).comp (algebraMap Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)))).toAlgebra
    letI := gK.sectionsAlgebra U''
    letI := algU''
    haveI := hKU''
    have hKUc : IsScalarTower K Γ(XK, (D.C c).U) F := IsScalarTower.of_algebraMap_eq (fun x => by
      show algebraMap K F x = algebraMap (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F (algebraMap Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) (algebraMap K Γ(XK, (D.C c).U) x))
      rw [← @IsScalarTower.algebraMap_apply K Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) _ _ _ (gK.sectionsAlgebra (D.C c).U)
        (D.C c).algebraU _ (D.C c).isScalarTowerU x, ← IsScalarTower.algebraMap_apply K (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F])
    haveI := hKUc
    haveI : IsFractionRing ((pullback z T.f).presheaf.stalk η') F := by
      have e : (((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ηU) F).comp (v.stalkMap ηU).hom).toAlgebra : Algebra ((pullback z T.f).presheaf.stalk η') F) =
          (inferInstance : Algebra ((pullback z T.f).presheaf.stalk η') F) :=
        Algebra.algebra_ext _ _ (fun r => (IsScalarTower.algebraMap_apply ((pullback z T.f).presheaf.stalk η') ((U₀ : Scheme.{u}).presheaf.stalk ηU) F r).symm)
      exact (congrArg (fun i : Algebra ((pullback z T.f).presheaf.stalk η') F => @IsLocalization _ _ (nonZeroDivisors _) F _ i) e).mp hfrac
    have hxpt : (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨(U₀ : Scheme.{u}).fromSpecStalk ηU, halgO⟩ :
              SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R ((U₀ : Scheme.{u}).presheaf.stalk ηU)))) (U₀.ι ≫ pullback.fst z f ≫ z)))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (U₀.ι ≫ pullback.fst z f ≫ z)
              ⟨U₀.ι ≫ pullback.snd z f, by rw [Category.assoc, ← pullback.condition]⟩) e)).1 =
        (NeronModelInfra.schemeHomOverComp
          (pointGenericFibre (K := K) (K' := F)
            (⟨X.fromSpecStalk ((pullback.snd z f).base (U₀.ι.base ηU)), halgX⟩ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU)))))) f))
          e).1 := by

      have hFpt : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU))) F)) ≫
            X.fromSpecStalk ((pullback.snd z f).base (U₀.ι.base ηU)) =
          Spec.map (CommRingCat.ofHom (algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ηU) F)) ≫
            (U₀ : Scheme.{u}).fromSpecStalk ηU ≫ (U₀.ι ≫ pullback.snd z f) := by
        rw [IsScalarTower.algebraMap_eq (X.presheaf.stalk ((pullback.snd z f).base (U₀.ι.base ηU)))
          ((U₀ : Scheme.{u}).presheaf.stalk ηU) F, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        erw [← Scheme.SpecMap_stalkMap_fromSpecStalk (U₀.ι ≫ pullback.snd z f) (x := ηU)]
        rfl
      simp only [NeronModelInfra.schemeHomOverComp_coe]
      rw [← Category.assoc, G2Glue.pointGenericFibre_comp_genericFibreRestrict K f (U₀.ι ≫ pullback.fst z f ≫ z)
        (U₀.ι ≫ pullback.snd z f) (by rw [Category.assoc, ← pullback.condition]) ηU
        ((pullback.snd z f).base (U₀.ι.base ηU)) halgO halgX F hFpt]
    have hleftη : TopFormOrder.topFormMap K K' Γ(XK, U'') F d ωU'' = TopFormOrder.topFormMap K K' Γ(XK, (D.C c).U) F d (D.C c).ωU :=
      hleft K' F _ _ (D.C c).U U'' (D.C c).hU hU'' (hxX.trans hxpt.symm) (hx''.trans htrans.symm)
        (D.C c).ωU ωU'' (D.C c).hωU hωU''

    have towUcF₀F : IsScalarTower Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hX : TopFormOrder.topFormMap K K' F F d (TopFormOrder.topFormMap K K Γ(XK, U'') F d ωU'') =
        TopFormOrder.topFormMap K K' (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F d
          ((D.C c).a • TopFormOrder.topFormMap R K ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) d (exteriorPower.ιMulti ((D.C c).Y.presheaf.stalk (D.C c).y) d (D.C c).b)) := by
      rw [@topFormMap_comp_topFormMap_self K K' Γ(XK, U'') F _ _ _ _ (gK.sectionsAlgebra U'') _ algU'' _ _ hKU'' _ d ωU'', hleftη, ← (D.C c).ha,
        @topFormMap_comp_topFormMap_tower K K' Γ(XK, (D.C c).U) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) F _ _ _ _ (gK.sectionsAlgebra (D.C c).U) _ _ (D.C c).algebraU _ _
          towUcF₀F (D.C c).algebraK (D.C c).isScalarTowerU _ _ hKatzTypeScalarEndomorphism _ hKUc d (D.C c).ωU]
    have hmin : TopFormOrder.addOrd ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) (D.C c).a ≤ T.n := hD.1 c T
    have hsq := NeronModelInfra.TopFormOrder.eq_addOrd_and_bijective_mapBaseChange_of_topFormMap_eq_of_addOrd_le R K (Z.presheaf.stalk ζ₀) K' ϖ hϖ hidxR'.map_maximalIdeal ((D.C c).Y.presheaf.stalk (D.C c).y) (FractionRing ((D.C c).Y.presheaf.stalk (D.C c).y)) hidxO₀.map_maximalIdeal
      d (D.C c).b (D.C c).a (D.C c).ha0 (T.Y.presheaf.stalk y₁) ((pullback z T.f).presheaf.stalk η') b₁ w₁ T.n hbc' ((U₀ : Scheme.{u}).presheaf.stalk ηU) F hO hbc
      (TopFormOrder.topFormMap K K Γ(XK, U'') F d ωU'') hread hX hmin
    exact ⟨⟨c, hsq.1⟩, hsq.2⟩
  refine ⟨hmain.1, ?_⟩

  haveI := Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange hmain.2
  exact inferInstance
end MinimalStalkFormallySmooth
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.exists_n_eq_and_formallySmooth_stalk_of_isOmegaMinimal_of_genericFibreRestrict_comp_eq_mul
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hωframe : Scheme.Modules.IsFrameOn ω ⊤)
    (hleft : (∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) gK)
        (U' U'' : XK.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(XK, U') F] [Algebra Γ(XK, U'') F],
        letI := gK.sectionsAlgebra U'; letI := gK.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(XK, U') F] [IsScalarTower K Γ(XK, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(XK, U')]^d (gK.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
          gK.topToSections d U' ω' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          gK.topToSections d U'' ω'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(XK, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(XK, U') F d ω'))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base)
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f)) (hη : (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R)
    (hmax : ∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η)
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1)
    (hgen : T.y ⤳ τ₀.1.base ⟨η, hηU⟩) :
    (∃ c : D.ι, T.n = (D.C c).n) ∧
      letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := (v.stalkMap ⟨η, hηU⟩).hom.toAlgebra
      Algebra.FormallySmooth ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) := by p2m_exact_reverting @_root_.FermatProofs.MinimalStalkFormallySmooth.solution
end
section

namespace FermatProofs.TranslationExtensionMinimalModel
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hωframe : Scheme.Modules.IsFrameOn ω ⊤)
    (hleft : (∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) gK)
        (U' U'' : XK.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(XK, U') F] [Algebra Γ(XK, U'') F],
        letI := gK.sectionsAlgebra U'; letI := gK.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(XK, U') F] [IsScalarTower K Γ(XK, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(XK, U')]^d (gK.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
          gK.topToSections d U' ω' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          gK.topToSections d U'' ω'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(XK, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(XK, U') F d ω'))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base) :
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
              ((Category.assoc _ _ _).trans τ.2.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1) ∧
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
              ((Category.assoc _ _ _).trans τ.2.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)).1)  := by
  classical
  have hL : ∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
      IsOpenImmersion
        (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
          ((Category.assoc _ _ _).trans τ.2.symm)) ∧
      (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
        pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
            (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
            (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
          (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
            (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1 := by
    intro Z z _ _ uK η hη hmax

    let ΦK : SchemeHomOver (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K)) gK :=
      LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
        (NeronModelInfra.schemeHomOverComp
          (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f, pullback.condition.symm⟩) e)

    obtain ⟨i, U₀, hηU, τ₀, hτ₀⟩ :=
      NeronModelInfra.exists_nhds_extension_chart_of_catchesIndexOnePoints K M (fun i => (hM i).2.2.1) hpts
        (pullback.fst z f ≫ z) ΦK η hη hmax
    haveI : Smooth (M.str i) := (hM i).1
    haveI : LocallyOfFiniteType (M.str i) := (hM i).2.2.1
    haveI : QuasiCompact (M.str i) := (hM i).2.2.2

    have hy' : (M.str i).base (τ₀.1.base ⟨η, hηU⟩) = IsLocalRing.closedPoint R := by
      have h2 := congrArg (fun φ => φ.base ⟨η, hηU⟩) τ₀.2
      simp only [Scheme.Hom.comp_base, TopCat.comp_app] at h2
      rw [h2]; exact hη

    obtain ⟨-, huniq, -⟩ :=
      NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens (M.str i)
    obtain ⟨ξ, ⟨⟨hξ, hξmax⟩, hξgen⟩, -⟩ := huniq _ hy'
    obtain ⟨hdom, hdvr, alg, halg, algK, hst, b, U, hU, algU, hstU, hx, ωU, hωU, a, ha, ha0⟩ :=
      NeronModelInfra.exists_componentReading_of_smooth_of_maximal_point K gK d ω hωframe
        (M.str i) (M.chart i) ξ hξ hξmax
    let T : ComponentReading R K gK d ω :=
      ⟨M.X i, M.str i, inferInstance, inferInstance, M.chart i, inferInstance, ξ, hξ, hξmax,
        hdom, hdvr, alg, halg, algK, hst, b, U, hU, algU, hstU, hx, ωU, hωU, a, ha, ha0⟩

    let v : (U₀ : Scheme.{u}) ⟶ pullback z T.f :=
      pullback.lift (U₀.ι ≫ pullback.fst z f) τ₀.1 ((Category.assoc _ _ _).trans τ₀.2.symm)
    have hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f := pullback.lift_fst _ _ _
    have hv₂ : v ≫ pullback.snd z T.f = τ₀.1 := pullback.lift_snd _ _ _

    obtain ⟨hdomO, hdomO', hfrac⟩ :=
      NeronModelInfra.isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift K LXK d ω X f e Z z uK η T U₀ hηU τ₀ hτ₀ v hv₁ hv₂
    obtain ⟨hn, hfs⟩ :=
      NeronModelInfra.exists_n_eq_and_formallySmooth_stalk_of_isOmegaMinimal_of_genericFibreRestrict_comp_eq_mul K LXK d ω hωframe hleft D hD X f e V j hyV hVK hjopen hjchart hcover
        Z z uK η hη hmax T U₀ hηU τ₀ hτ₀ v hv₁ hv₂ hξgen
    exact NeronModelInfra.exists_nhds_translation_extension_isOpenImmersion_of_formallySmooth_stalk_of_isOmegaMinimal K LXK d ω D hD X f e V j hyV hVK hjopen hjchart hcover
      Z z uK η hη hmax T U₀ hηU τ₀ hτ₀ v hv₁ hv₂ hξgen hn hdomO hdomO' hfrac hfs
  refine ⟨hL, ?_⟩

  intro Z z _ _ uK η hη hmax
  obtain ⟨U, hU, τ, h1, h2⟩ := hL Z z uK η hη hmax
  refine ⟨U, hU, τ, h1, ?_⟩
  rw [h2, hcomm.mul_comm]
end TranslationExtensionMinimalModel
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.forall_nhds_translation_extension_isOpenImmersion_of_isOmegaMinimal_of_openCover_of_isCommutative
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤)) (hωframe : Scheme.Modules.IsFrameOn ω ⊤)
    (hleft : (∀ (L F : Type u) [Field L] [Field F] [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
        (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K L))) gK)
        (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap K F))) gK)
        (U' U'' : XK.Opens) (hU' : IsAffineOpen U') (hU'' : IsAffineOpen U'')
        [Algebra Γ(XK, U') F] [Algebra Γ(XK, U'') F],
        letI := gK.sectionsAlgebra U'; letI := gK.sectionsAlgebra U''
        ∀ [IsScalarTower K Γ(XK, U') F] [IsScalarTower K Γ(XK, U'') F],
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U') F)) ≫ hU'.fromSpec = x.1 →
        Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U'') F)) ≫ hU''.fromSpec =
          (LXK.mul (Spec.map (CommRingCat.ofHom (algebraMap K F)))
            ⟨Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ a.1, by
              rw [Category.assoc, a.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]⟩ x).1 →
        ∀ (ω' : ⋀[Γ(XK, U')]^d (gK.kaehlerPresheaf.obj (op U')))
          (ω'' : ⋀[Γ(XK, U'')]^d (gK.kaehlerPresheaf.obj (op U''))),
          gK.topToSections d U' ω' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          gK.topToSections d U'' ω'' = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω →
          TopFormOrder.topFormMap K L Γ(XK, U'') F d ω'' = TopFormOrder.topFormMap K L Γ(XK, U') F d ω'))
    (D : MinimalComponentData R K gK d ω) (hD : D.IsOmegaMinimal)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (V : ∀ c : D.ι, ((D.C c).Y).Opens) (j : ∀ c : D.ι, SchemeHomOver ((V c).ι ≫ (D.C c).f) f)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (hyV : ∀ c, (D.C c).y ∈ V c)
    (hVK : ∀ c (y' : ↥(D.C c).Y), (D.C c).f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V c)
    (hjopen : ∀ c, IsOpenImmersion (j c).1)
    (hjchart : ∀ c, (genericFibreRestrict R K f ((V c).ι ≫ (D.C c).f) (j c)).1 ≫ e.1 =
      (genericFibreRestrict R K (D.C c).f ((V c).ι ≫ (D.C c).f) ⟨(V c).ι, rfl⟩).1 ≫ (D.C c).e.1)
    (hcover : ∀ x : ↥X, ∃ c, x ∈ Set.range (j c).1.base) :
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
              ((Category.assoc _ _ _).trans τ.2.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1) ∧
    (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
        (η : ↑(pullback z f)), (pullback.fst z f ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z f), y ⤳ η → (pullback.fst z f ≫ z).base y = IsLocalRing.closedPoint R → y = η) →
        ∃ (U : (pullback z f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) f),
          IsOpenImmersion
            (pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.1
              ((Category.assoc _ _ _).trans τ.2.symm)) ∧
          (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K f (U.ι ≫ pullback.fst z f ≫ z) τ) e).1 =
            pullback.map (U.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)).1) := by p2m_exact_reverting @_root_.FermatProofs.TranslationExtensionMinimalModel.solution
end
