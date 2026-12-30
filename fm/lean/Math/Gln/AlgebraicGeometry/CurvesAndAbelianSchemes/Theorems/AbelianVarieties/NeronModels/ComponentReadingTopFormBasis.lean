import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronTopFormMapComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.TopDifferentialsAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.GenericFibreOpenImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.KaehlerLocalBasis
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.AffinePreimagePushout
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.UniformizerPrimeInStalk
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.OfGenericFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Differentials.KaehlerAffineSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronOrderComparison
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronIntegralTopForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronBasisTopFormGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.NeronModels.StalkIndexOneExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
section
namespace FermatProofs.TopFormSpanLocalizationAway

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder

namespace LaurentTopExteriorPowerGenerator

theorem orderEmbedding_fin_eq_id {d : ℕ} (f : Fin d ↪o Fin d) : (f : Fin d → Fin d) = id := by
  have hs : Function.Surjective f := Finite.surjective_of_injective f.injective
  have h1 : Set.range (f : Fin d → Fin d) = Set.range (id : Fin d → Fin d) := by
    rw [Set.range_id, Set.range_eq_univ.mpr hs]
  exact (f.strictMono.range_inj strictMono_id).mp h1

theorem exists_smul_ιMulti_and_smul_injective {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (d : ℕ) (b : Module.Basis (Fin d) A M) :
    (∀ η : ⋀[A]^d M, ∃ c : A, η = c • exteriorPower.ιMulti A d b) ∧
      ∀ c c' : A, c • exteriorPower.ιMulti A d b = c' • exteriorPower.ιMulti A d b → c = c' := by
  classical
  let B := b.exteriorPower d
  let s₀ : Set.powersetCard (Fin d) d := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  have hs : ∀ s : Set.powersetCard (Fin d) d, s = s₀ := by
    intro s
    apply Subtype.ext
    show s.val = Finset.univ
    exact Finset.eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.prop)
  have hB : B s₀ = exteriorPower.ιMulti A d b := by
    rw [show B s₀ = exteriorPower.ιMulti_family A d b s₀ from exteriorPower.basis_apply A d b s₀]
    unfold exteriorPower.ιMulti_family
    congr 1
    funext i
    show b ((Set.powersetCard.ofFinEmbEquiv.symm s₀ : Fin d ↪o Fin d) i) = b i
    rw [orderEmbedding_fin_eq_id]
    rfl
  refine ⟨fun η => ⟨B.repr η s₀, ?_⟩, fun c c' hc => ?_⟩
  · rw [← hB]
    conv_lhs => rw [← B.sum_repr η]
    rw [Fintype.sum_eq_single s₀ (fun s hs' => absurd (hs s) hs')]
  · rw [← hB] at hc
    have h := congrArg (fun x => B.repr x s₀) hc
    simpa [B.repr_self] using h

end LaurentTopExteriorPowerGenerator

theorem solution
    (R K B B' : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R])) :
    letI := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))
    Submodule.span B' {topFormMap R K B B' d (exteriorPower.ιMulti B d β)} = ⊤ ∧
      ∀ σ : ⋀[B']^d (Ω[B'⁄K]), Submodule.span B' {σ} = ⊤ →
        ∃ u : B'ˣ, σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := by
  classical
  letI instB := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))

  have hM : Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ) = Submonoid.powers (algebraMap R B ϖ) :=
    Submonoid.map_powers _ _
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ)) B' := by
    rw [hM]; infer_instance

  haveI : IsLocalizedModule (Submonoid.powers ϖ) ((KaehlerDifferential.map R K B B').restrictScalars R) :=
    KaehlerDifferential.isLocalizedModule R K B B' (Submonoid.powers ϖ)
  haveI : IsLocalizedModule (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ))
      (KaehlerDifferential.map R K B B') :=
    IsLocalizedModule.of_restrictScalars (Submonoid.powers ϖ) _

  let bK : Module.Basis (Fin d) B' (Ω[B'⁄K]) :=
    β.ofIsLocalizedModule B' (Algebra.algebraMapSubmonoid B (Submonoid.powers ϖ)) (KaehlerDifferential.map R K B B')
  set v : Fin d → Ω[B'⁄K] := fun i => KaehlerDifferential.map R K B B' (β i) with hv
  have hbK : (bK : Fin d → Ω[B'⁄K]) = v := by
    funext i; simp only [bK, Module.Basis.ofIsLocalizedModule_apply, hv]

  have hρ : topFormMap R K B B' d (exteriorPower.ιMulti B d β) = exteriorPower.ιMulti B' d v := by
    show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R K B B' d) (exteriorPower.ιMulti B d β) = _
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  obtain ⟨hspan, hfree⟩ := LaurentTopExteriorPowerGenerator.exists_smul_ιMulti_and_smul_injective d bK
  rw [hbK] at hspan hfree
  rw [hρ]
  refine ⟨?_, fun σ hσ => ?_⟩
  ·
    refine Submodule.eq_top_iff'.mpr fun η => ?_
    obtain ⟨c, hc⟩ := hspan η
    exact hc ▸ Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  ·
    obtain ⟨c, hc⟩ := hspan σ
    have hmem : exteriorPower.ιMulti B' d v ∈ Submodule.span B' {σ} := by rw [hσ]; trivial
    obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hmem
    have hgc : g * c = 1 := hfree _ _ (by rw [mul_smul, ← hc, hg, one_smul])
    exact ⟨⟨c, g, by rw [mul_comm]; exact hgc, hgc⟩, hc⟩
end TopFormSpanLocalizationAway
end FermatProofs
end
section

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder

theorem NeronModelInfra.TopFormOrder.span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
    (R K B B' : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R])) :
    letI := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))
    Submodule.span B' {topFormMap R K B B' d (exteriorPower.ιMulti B d β)} = ⊤ ∧
      ∀ σ : ⋀[B']^d (Ω[B'⁄K]), Submodule.span B' {σ} = ⊤ →
        ∃ u : B'ˣ, σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := by p2m_exact_reverting @_root_.FermatProofs.TopFormSpanLocalizationAway.solution
end
section
namespace FermatProofs.S_IsNoetherianRing_exists_unit_mul_zpow_eq_of_span_singleton_isPrime

set_option autoImplicit false

theorem solution
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : (Ideal.span {π}).IsPrime) (hπ0 : π ≠ 0)
    (a : K) (hab : ∃ (m : ℕ) (b : A), a * algebraMap A K π ^ m = algebraMap A K b)
    (hac : ∃ (m : ℕ) (c : A), a⁻¹ * algebraMap A K π ^ m = algebraMap A K c) (ha0 : a ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), a = algebraMap A K (u : A) * algebraMap A K π ^ n := by
  classical
  obtain ⟨m, b, hb⟩ := hab
  obtain ⟨m', c, hc⟩ := hac
  have hprime : Prime π := (Ideal.span_singleton_prime hπ0).mp hπ
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hP : algebraMap A K π ≠ 0 := fun h => hπ0 (hinj (by rw [h, map_zero]))

  have hbc : b * c = π ^ (m + m') := by
    apply hinj
    rw [map_mul, map_pow, ← hb, ← hc, pow_add]
    calc a * algebraMap A K π ^ m * (a⁻¹ * algebraMap A K π ^ m')
        = (a * a⁻¹) * (algebraMap A K π ^ m * algebraMap A K π ^ m') := by ring
      _ = algebraMap A K π ^ m * algebraMap A K π ^ m' := by rw [mul_inv_cancel₀ ha0, one_mul]
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_mul] at hbc; exact pow_ne_zero _ hπ0 hbc.symm
  have hc0 : c ≠ 0 := by
    intro h; rw [h, mul_zero] at hbc; exact pow_ne_zero _ hπ0 hbc.symm

  obtain ⟨i, b₀, hb₀, rfl⟩ := WfDvdMonoid.max_power_factor' hb0 hprime.not_unit
  obtain ⟨j, c₀, hc₀, rfl⟩ := WfDvdMonoid.max_power_factor' hc0 hprime.not_unit

  have hkey : π ^ (i + j) * (b₀ * c₀) = π ^ (m + m') := by
    rw [← hbc]; ring
  have hndvd : ¬ π ∣ b₀ * c₀ := fun h => (hprime.dvd_or_dvd h).elim hb₀ hc₀
  have hunit : b₀ * c₀ = 1 := by
    rcases le_total (i + j) (m + m') with hle | hle
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add π (i + j) d] at hkey
      have h1 : b₀ * c₀ = π ^ d := mul_left_cancel₀ (pow_ne_zero _ hπ0) hkey
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [h1, hd0, pow_zero]
      · exact absurd (h1 ▸ dvd_pow_self π hdpos.ne') hndvd
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add π (m + m') d, mul_assoc] at hkey
      have h1 : π ^ d * (b₀ * c₀) = 1 := mul_left_cancel₀ (pow_ne_zero _ hπ0) (hkey.trans (mul_one _).symm)
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · rw [hd0, pow_zero, one_mul] at h1; exact h1
      · exfalso
        apply hprime.not_unit
        exact isUnit_of_dvd_one (Dvd.dvd.trans (dvd_pow_self π hdpos.ne') (Dvd.intro _ h1))
  refine ⟨(i : ℤ) - (m : ℤ), Units.mkOfMulEqOne b₀ c₀ hunit, ?_⟩
  rw [Units.val_mkOfMulEqOne]

  have ha : a = algebraMap A K (π ^ i * b₀) / algebraMap A K π ^ m := by
    rw [eq_div_iff (pow_ne_zero _ hP), hb]
  rw [ha, map_mul, map_pow, zpow_sub₀ hP, zpow_natCast, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  ring
end S_IsNoetherianRing_exists_unit_mul_zpow_eq_of_span_singleton_isPrime
end FermatProofs
end
section

set_option autoImplicit false

theorem IsNoetherianRing.exists_unit_mul_zpow_eq_of_span_singleton_isPrime
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : (Ideal.span {π}).IsPrime) (hπ0 : π ≠ 0)
    (a : K) (hab : ∃ (m : ℕ) (b : A), a * algebraMap A K π ^ m = algebraMap A K b)
    (hac : ∃ (m : ℕ) (c : A), a⁻¹ * algebraMap A K π ^ m = algebraMap A K c) (ha0 : a ≠ 0) :
    ∃ (n : ℤ) (u : Aˣ), a = algebraMap A K (u : A) * algebraMap A K π ^ n := by p2m_exact_reverting @_root_.FermatProofs.S_IsNoetherianRing_exists_unit_mul_zpow_eq_of_span_singleton_isPrime.solution
end
section
namespace FermatProofs.TopFormUnitPowerOfSpan

set_option autoImplicit false

p2m_open "NeronModelInfra NeronModelInfra.TopFormOrder"

universe u

namespace TopFormMapFunctoriality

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
    [IsScalarTower R' O F] [IsScalarTower R' K' F] (n : ℕ) (v : Fin n → Ω[O⁄R']) :
    topFormMap R' K' O F n (exteriorPower.ιMulti O n v) =
      exteriorPower.ιMulti F n (fun i => KaehlerDifferential.map R' K' O F (v i)) := by
  letI := moduleAlong O F (⋀[F]^n (Ω[F⁄K']))
  show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F n) (exteriorPower.ιMulti O n v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

end TopFormMapFunctoriality

theorem solution
    (R K B B' O : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R]))
    (σ : ⋀[B']^d (Ω[B'⁄K])) (hσ : Submodule.span B' {σ} = ⊤)
    [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra B O] [Algebra R O] [IsScalarTower R B O]
    (M : Submonoid B) [IsLocalization M O]
    (hϖ0 : algebraMap R O ϖ ≠ 0) (hϖ : (Ideal.span {algebraMap R O ϖ}).IsPrime) :
    ∃ (b' : Module.Basis (Fin d) O (Ω[O⁄R])) (w : Oˣ) (m : ℤ),
      (∀ i, b' i = KaehlerDifferential.map R R B O (β i)) ∧
      ∀ (F : Type u) [Field F] [Algebra O F] [Algebra R F] [Algebra K F] [Algebra B F] [Algebra B' F]
        [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower B O F] [IsScalarTower R B F]
        [IsScalarTower B B' F] [IsScalarTower K B' F],
        topFormMap K K B' F d σ =
          (algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^ m) •
            topFormMap R K O F d (exteriorPower.ιMulti O d b') := by
  classical

  haveI hloc : IsLocalizedModule M (KaehlerDifferential.map R R B O) :=
    KaehlerDifferential.isLocalizedModule_map R B O M
  let b' : Module.Basis (Fin d) O (Ω[O⁄R]) := β.ofIsLocalizedModule O M (KaehlerDifferential.map R R B O)
  have hb' : ∀ i, b' i = KaehlerDifferential.map R R B O (β i) := fun i =>
    β.ofIsLocalizedModule_apply O M (KaehlerDifferential.map R R B O) i

  obtain ⟨-, hlaur⟩ :=
    NeronModelInfra.TopFormOrder.span_topFormMap_iotaMulti_eq_top_and_exists_units_eq_smul_of_isLocalization_away
      R K B B' ϖ d β
  obtain ⟨u, hu⟩ := hlaur σ hσ

  obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hbk⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R B ϖ)) (u : B')
  obtain ⟨⟨c, ⟨_, l, rfl⟩⟩, hcl⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R B ϖ)) ((u⁻¹ : B'ˣ) : B')
  simp only at hbk hcl

  have hbc' : algebraMap B B' (b * c) = algebraMap B B' (algebraMap R B ϖ ^ (k + l)) := by
    have hu1 : (u : B') * ((u⁻¹ : B'ˣ) : B') = 1 := Units.mul_inv u
    rw [map_mul, ← hbk, ← hcl]
    simp only [map_pow, map_mul, pow_add]
    linear_combination (algebraMap B B' (algebraMap R B ϖ) ^ k * algebraMap B B' (algebraMap R B ϖ) ^ l) * hu1
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap R B ϖ)) hbc'
  simp only at hN

  set π : O := algebraMap R O ϖ with hπ
  have hπB : algebraMap B O (algebraMap R B ϖ) = π := (IsScalarTower.algebraMap_apply R B O ϖ).symm
  have hbc : algebraMap B O b * algebraMap B O c = π ^ (k + l) := by
    have := congrArg (algebraMap B O) hN
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, hπB] at this
    exact mul_left_cancel₀ (pow_ne_zero N hϖ0) this
  have hb0 : algebraMap B O b ≠ 0 := by
    intro h0; apply pow_ne_zero (k + l) hϖ0; rw [← hbc, h0, zero_mul]

  let L := FractionRing O
  have hπL : algebraMap O L π ≠ 0 := fun e => hϖ0 ((IsFractionRing.injective O L) (by rw [e, map_zero]))
  have hbL : algebraMap O L (algebraMap B O b) ≠ 0 :=
    fun e => hb0 ((IsFractionRing.injective O L) (by rw [e, map_zero]))
  set a : L := algebraMap O L (algebraMap B O b) / algebraMap O L π ^ k with ha
  have ha0 : a ≠ 0 := div_ne_zero hbL (pow_ne_zero _ hπL)
  obtain ⟨n, w, hw⟩ :=
    IsNoetherianRing.exists_unit_mul_zpow_eq_of_span_singleton_isPrime π hϖ hϖ0 a
      ⟨k, algebraMap B O b, by rw [ha, div_mul_cancel₀ _ (pow_ne_zero _ hπL)]⟩
      ⟨l, algebraMap B O c, by
        rw [ha, inv_div, div_mul_eq_mul_div, ← pow_add, div_eq_iff hbL, ← map_pow, ← hbc, map_mul]
        exact mul_comm _ _⟩
      ha0

  have hO : algebraMap B O b * π ^ (-(n + k)).toNat = (w : O) * π ^ (n + k).toNat := by
    apply IsFractionRing.injective O L
    rw [map_mul, map_mul, map_pow, map_pow]
    have e1 : algebraMap O L (algebraMap B O b) = a * algebraMap O L π ^ k := by
      rw [ha, div_mul_cancel₀ _ (pow_ne_zero _ hπL)]
    rw [e1, hw]
    rw [← zpow_natCast (algebraMap O L π) k, ← zpow_natCast (algebraMap O L π) (-(n+k)).toNat,
      ← zpow_natCast (algebraMap O L π) (n+k).toNat, mul_assoc, mul_assoc, ← zpow_add₀ hπL, ← zpow_add₀ hπL]
    congr 2
    have := (n + k).toNat_sub_toNat_neg
    omega
  refine ⟨b', w, n, hb', ?_⟩

  intro F _ _ _ _ _ _ _ _ _ _ _ _
  letI := moduleAlong B' F (⋀[F]^d (Ω[F⁄K]))
  letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K]))
  letI := moduleAlong B B' (⋀[B']^d (Ω[B'⁄K]))

  have hϖF : algebraMap O F (algebraMap R O ϖ) = algebraMap K F (algebraMap R K ϖ) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hϖF0 : algebraMap O F (algebraMap R O ϖ) ≠ 0 := by
    rw [hϖF]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := K) ϖ).map (algebraMap K F)).ne_zero

  have hρ : topFormMap K K B' F d (topFormMap R K B B' d (exteriorPower.ιMulti B d β)) =
      topFormMap R K O F d (exteriorPower.ιMulti O d b') := by
    rw [NeronModelInfra.TopFormOrder.topFormMap_topFormMap, TopFormMapFunctoriality.topFormMap_ιMulti,
      TopFormMapFunctoriality.topFormMap_ιMulti]
    congr 1
    funext i
    rw [hb', TopFormMapFunctoriality.kaehlerMap_kaehlerMap R R K B O F]

  have huF : algebraMap B' F (u : B') = algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^ n := by
    set p := algebraMap O F π with hp
    have hp0 : p ≠ 0 := hϖF0

    have e1 : algebraMap B' F (u : B') * p ^ k = algebraMap O F (algebraMap B O b) := by
      have := congrArg (algebraMap B' F) hbk
      simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply B B' F] at this
      simp only [IsScalarTower.algebraMap_apply B O F, hπB] at this
      exact this

    have e2 := congrArg (algebraMap O F) hO
    rw [map_mul, map_mul, map_pow, map_pow] at e2
    have e3 : algebraMap B' F (u : B') * p ^ (k + (-(n + k)).toNat) = algebraMap O F (w : O) * p ^ (n + k).toNat := by
      rw [pow_add, ← mul_assoc, e1, e2]
    have h3 : algebraMap B' F (u : B') =
        algebraMap O F (w : O) * p ^ (n + k).toNat * (p ^ (k + (-(n + k)).toNat))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hp0), e3]
    rw [h3, ← zpow_natCast p (n + k).toNat, ← zpow_natCast p (k + (-(n + k)).toNat), ← zpow_neg, mul_assoc,
      ← zpow_add₀ hp0]
    congr 2
    have := (n + k).toNat_sub_toNat_neg
    push_cast
    omega

  have hσ' : σ = (u : B') • topFormMap R K B B' d (exteriorPower.ιMulti B d β) := hu
  rw [hσ', LinearMap.map_smul]
  change algebraMap B' F (u : B') • topFormMap K K B' F d (topFormMap R K B B' d (exteriorPower.ιMulti B d β)) = _
  rw [hρ, huF]
end TopFormUnitPowerOfSpan
end FermatProofs
end
section

set_option autoImplicit false

open NeronModelInfra TopFormOrder

universe u

theorem NeronModelInfra.TopFormOrder.exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_span_singleton_eq_top
    (R K B B' O : Type u) [CommRing R] [CommRing K] [Algebra R K] (ϖ : R) [IsLocalization.Away ϖ K]
    [CommRing B] [Algebra R B] [CommRing B'] [Algebra B B'] [Algebra K B'] [Algebra R B']
    [IsScalarTower R B B'] [IsScalarTower R K B'] [IsLocalization.Away (algebraMap R B ϖ) B']
    (d : ℕ) (β : Module.Basis (Fin d) B (Ω[B⁄R]))
    (σ : ⋀[B']^d (Ω[B'⁄K])) (hσ : Submodule.span B' {σ} = ⊤)
    [CommRing O] [IsDomain O] [IsNoetherianRing O] [Algebra B O] [Algebra R O] [IsScalarTower R B O]
    (M : Submonoid B) [IsLocalization M O]
    (hϖ0 : algebraMap R O ϖ ≠ 0) (hϖ : (Ideal.span {algebraMap R O ϖ}).IsPrime) :
    ∃ (b' : Module.Basis (Fin d) O (Ω[O⁄R])) (w : Oˣ) (m : ℤ),
      (∀ i, b' i = KaehlerDifferential.map R R B O (β i)) ∧
      ∀ (F : Type u) [Field F] [Algebra O F] [Algebra R F] [Algebra K F] [Algebra B F] [Algebra B' F]
        [IsScalarTower R O F] [IsScalarTower R K F] [IsScalarTower B O F] [IsScalarTower R B F]
        [IsScalarTower B B' F] [IsScalarTower K B' F],
        topFormMap K K B' F d σ =
          (algebraMap O F (w : O) * algebraMap O F (algebraMap R O ϖ) ^ m) •
            topFormMap R K O F d (exteriorPower.ιMulti O d b') := by p2m_exact_reverting @_root_.FermatProofs.TopFormUnitPowerOfSpan.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_map_topToSections_eq_topToSections_topFormMap

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace TopSectionsNaturality

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)

noncomputable abbrev pre : X.PresheafOfModules :=
  (Scheme.Modules.presheafExteriorPower X d).obj f.kaehler.val

noncomputable def unitD (W : X.Opens) : (⋀[Γ(X, W)]^d Γ(f.kaehler, W)) → Γ(f.topDifferentials d, W) :=
  fun w => ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f d)).app
    (op W) (show (pre f d).obj (op W) from w)

lemma topToSections_eq (W : X.Opens) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    f.topToSections d W s = unitD f d W (exteriorPower.map d (f.kaehlerToSectionsₗ W) s) := rfl

lemma unitD_add (W : X.Opens) (w w' : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (w + w') = unitD f d W w + unitD f d W w' :=
  map_add (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f d)).app
    (op W)).hom _ _

lemma unitD_smul (W : X.Opens) (r : Γ(X, W)) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    unitD f d W (r • w) = r • unitD f d W w :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (pre f d)).app
    (op W)).hom.map_smul r _

noncomputable abbrev resD {W' W : X.Opens} (h : W' ≤ W) (s : Γ(f.topDifferentials d, W)) :
    Γ(f.topDifferentials d, W') :=
  (f.topDifferentials d).presheaf.map (homOfLE h).op s

lemma resD_resD {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂) (s : Γ(f.topDifferentials d, W₁)) :
    resD f d h₃₂ (resD f d h₂₁ s) = resD f d (h₃₂.trans h₂₁) s := by
  change ((f.topDifferentials d).presheaf.map (homOfLE h₂₁).op ≫
    (f.topDifferentials d).presheaf.map (homOfLE h₃₂).op) s = _
  rw [← Functor.map_comp]
  rfl

lemma resD_smul {W' W : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : Γ(f.topDifferentials d, W)) :
    resD f d h (r • s) = X.presheaf.map (homOfLE h).op r • resD f d h s :=
  Scheme.Modules.map_smul _ (homOfLE h) r s

noncomputable abbrev preMap {W W' : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    ⋀[Γ(X, W')]^d Γ(f.kaehler, W') :=
  show ⋀[Γ(X, W')]^d Γ(f.kaehler, W') from (pre f d).map (homOfLE h).op (show (pre f d).obj (op W) from w)

lemma preMap_ιMulti {W W' : X.Opens} (h : W' ≤ W) (m : Fin d → Γ(f.kaehler, W)) :
    preMap f d h (exteriorPower.ιMulti _ d m) =
      exteriorPower.ιMulti _ d (fun k => (f.kaehler.presheaf.map (homOfLE h).op : Γ(f.kaehler, W) ⟶ _) (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti d f.kaehler.val (homOfLE h).op m

lemma preMap_preMap {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂) (w : ⋀[Γ(X, W₁)]^d Γ(f.kaehler, W₁)) :
    preMap f d h₃₂ (preMap f d h₂₁ w) = preMap f d (h₃₂.trans h₂₁) w := by
  change _ = (pre f d).map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op) (show (pre f d).obj (op W₁) from w)
  rw [PresheafOfModules.map_comp_apply]

lemma resD_unitD {W' W : X.Opens} (h : W' ≤ W) (w : ⋀[Γ(X, W)]^d Γ(f.kaehler, W)) :
    resD f d h (unitD f d W w) = unitD f d W' (preMap f d h w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (pre f d))).naturality (homOfLE h).op
  exact (congrArg (fun φ => φ.hom (show (pre f d).obj (op W) from w)) hnat).symm

noncomputable abbrev pmap {W W' : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    (f.kaehlerPresheaf.obj (op W') : Type u) :=
  (f.kaehlerPresheaf.map (homOfLE i).op).hom w

lemma pmap_pmap {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (w : (f.kaehlerPresheaf.obj (op W₁) : Type u)) :
    pmap f h₃₂ (pmap f h₂₁ w) = pmap f (h₃₂.trans h₂₁) w := by
  change _ = (f.kaehlerPresheaf.map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op)).hom w
  rw [PresheafOfModules.map_comp_apply]

lemma res_kaehlerToSections {W' W : X.Opens} (i : W' ≤ W) (w : (f.kaehlerPresheaf.obj (op W) : Type u)) :
    f.kaehler.val.presheaf.map (homOfLE i).op (f.kaehlerToSections W w) = f.kaehlerToSections W' (pmap f i w) := by
  have hnat := (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    f.kaehlerPresheaf)).naturality (homOfLE i).op
  exact (congrArg (fun φ => φ.hom w) hnat).symm

noncomputable abbrev preK : X.PresheafOfModules := PresheafOfModules.exteriorPower d f.kaehlerPresheaf

noncomputable abbrev emap {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    ⋀[Γ(X, W')]^d (f.kaehlerPresheaf.obj (op W')) :=
  show ⋀[Γ(X, W')]^d (f.kaehlerPresheaf.obj (op W')) from
    (preK f d).map (homOfLE h).op (show (preK f d).obj (op W) from s)

lemma exteriorRes_exteriorProduct {W W' : X.Opens} (h : W' ≤ W) (m : Fin d → (f.kaehlerPresheaf.obj (op W) : Type u)) :
    emap f d h (exteriorPower.ιMulti _ d m) = exteriorPower.ιMulti _ d (fun k => pmap f h (m k)) :=
  PresheafOfModules.exteriorPower_map_ιMulti d f.kaehlerPresheaf (homOfLE h).op m

lemma extendedMap_comp {W₁ W₂ W₃ : X.Opens} (h₂₁ : W₂ ≤ W₁) (h₃₂ : W₃ ≤ W₂)
    (s : ⋀[Γ(X, W₁)]^d (f.kaehlerPresheaf.obj (op W₁))) :
    emap f d h₃₂ (emap f d h₂₁ s) = emap f d (h₃₂.trans h₂₁) s := by
  change _ = (preK f d).map ((homOfLE h₂₁).op ≫ (homOfLE h₃₂).op) (show (preK f d).obj (op W₁) from s)
  rw [PresheafOfModules.map_comp_apply]

lemma emap_add {W W' : X.Opens} (h : W' ≤ W) (s s' : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    emap f d h (s + s') = emap f d h s + emap f d h s' :=
  map_add ((preK f d).map (homOfLE h).op).hom _ _

lemma exteriorRes_smul {W W' : X.Opens} (h : W' ≤ W) (r : Γ(X, W)) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    emap f d h (r • s) = X.presheaf.map (homOfLE h).op r • emap f d h s :=
  (preK f d).map_smul (homOfLE h).op r (show (preK f d).obj (op W) from s)

noncomputable abbrev Λ (W : X.Opens) :
    ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W)) →ₗ[Γ(X, W)] ⋀[Γ(X, W)]^d Γ(f.kaehler, W) :=
  exteriorPower.map d (f.kaehlerToSectionsₗ W)

set_option maxHeartbeats 6400000 in

lemma preMap_Λ {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    preMap f d h (Λ f d W s) = Λ f d W' (emap f d h s) := by
  have key : ∀ s ∈ Submodule.span Γ(X, W) (Set.range (exteriorPower.ιMulti Γ(X, W) d
      (M := (f.kaehlerPresheaf.obj (op W) : Type u)))),
      preMap f d h (Λ f d W s) = Λ f d W' (emap f d h s) := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [exteriorRes_exteriorProduct]
      show preMap f d h (exteriorPower.map d (f.kaehlerToSectionsₗ W) (exteriorPower.ιMulti _ d m)) =
        exteriorPower.map d (f.kaehlerToSectionsₗ W') (exteriorPower.ιMulti _ d (fun k => pmap f h (m k)))
      rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, preMap_ιMulti]
      congr 1
      funext k
      exact res_kaehlerToSections f h (m k)
    | zero =>
      have e0 : emap f d h 0 = 0 := map_zero ((preK f d).map (homOfLE h).op).hom
      have p0 : preMap f d h 0 = 0 := map_zero ((pre f d).map (homOfLE h).op).hom
      rw [(Λ f d W).map_zero, e0, (Λ f d W').map_zero, p0]
    | add y z _ _ hy hz =>
      rw [(Λ f d W).map_add y z, emap_add, (Λ f d W').map_add, ← hy, ← hz]
      exact map_add ((pre f d).map (homOfLE h).op).hom _ _
    | smul r y _ hy =>
      rw [(Λ f d W).map_smul r y, exteriorRes_smul, (Λ f d W').map_smul, ← hy]
      exact (pre f d).map_smul (homOfLE h).op r (show (pre f d).obj (op W) from Λ f d W y)
  exact key s (by rw [exteriorPower.ιMulti_span]; trivial)

lemma resD_top {W W' : X.Opens} (h : W' ≤ W) (s : ⋀[Γ(X, W)]^d (f.kaehlerPresheaf.obj (op W))) :
    resD f d h (f.topToSections d W s) = f.topToSections d W' (emap f d h s) := by
  rw [topToSections_eq, topToSections_eq, resD_unitD, preMap_Λ]

lemma pmap_d {W W' : X.Opens} (h : W' ≤ W) (x : X.presheaf.obj (op W)) :
    pmap f h (CommRingCat.KaehlerDifferential.d x) =
      CommRingCat.KaehlerDifferential.d (X.presheaf.map (homOfLE h).op x) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d f.constToPresheaf (homOfLE h).op x

theorem topFormMap_ιMulti (R' K' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O] [Algebra R' O] [CommRing F] [Algebra O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' K' F] (n : ℕ) (v : Fin n → Ω[O⁄R']) :
    NeronModelInfra.TopFormOrder.topFormMap R' K' O F n (exteriorPower.ιMulti O n v) =
      exteriorPower.ιMulti F n (fun i => KaehlerDifferential.map R' K' O F (v i)) := by
  letI := NeronModelInfra.TopFormOrder.moduleAlong O F (⋀[F]^n (Ω[F⁄K']))
  show exteriorPower.alternatingMapLinearEquiv (NeronModelInfra.TopFormOrder.ιMultiAlong R' K' O F n)
    (exteriorPower.ιMulti O n v) = _
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

section restr

variable {W W' : X.Opens} (h : W' ≤ W)

lemma pmap_eq_map :
    letI := f.sectionsAlgebra W; letI := f.sectionsAlgebra W'
    letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ [IsScalarTower A (X.presheaf.obj (op W)) (X.presheaf.obj (op W'))]
      (w : Ω[(X.presheaf.obj (op W))⁄A]),
      pmap f h w = KaehlerDifferential.map A A (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) w := by
  intro _ w
  letI := f.sectionsAlgebra W; letI := f.sectionsAlgebra W'
  letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have hw : w ∈ Submodule.span (X.presheaf.obj (op W)) (Set.range (KaehlerDifferential.D A (X.presheaf.obj (op W)))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hw using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]
      exact pmap_d f h x
  | zero =>
      rw [map_zero]; exact map_zero (f.kaehlerPresheaf.map (homOfLE h).op).hom
  | add y z _ _ hy hz =>
      rw [map_add, ← hy, ← hz]; exact map_add (f.kaehlerPresheaf.map (homOfLE h).op).hom _ _
  | smul r y _ hy =>
      rw [LinearMap.map_smul, ← hy,
        ← algebraMap_smul (A := X.presheaf.obj (op W')) (M := Ω[(X.presheaf.obj (op W'))⁄A]) r (pmap f h y)]
      exact (f.kaehlerPresheaf).map_smul (homOfLE h).op r y

set_option maxHeartbeats 3200000 in

lemma exteriorRes_eq_topFormMap :
    letI := f.sectionsAlgebra W; letI := f.sectionsAlgebra W'
    letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ [IsScalarTower A (X.presheaf.obj (op W)) (X.presheaf.obj (op W'))]
      (s : ⋀[X.presheaf.obj (op W)]^d (f.kaehlerPresheaf.obj (op W))),
      emap f d h s = NeronModelInfra.TopFormOrder.topFormMap A A (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) d s := by
  intro _ s
  letI := f.sectionsAlgebra W; letI := f.sectionsAlgebra W'
  letI : Algebra (X.presheaf.obj (op W)) (X.presheaf.obj (op W')) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI := NeronModelInfra.TopFormOrder.moduleAlong (X.presheaf.obj (op W)) (X.presheaf.obj (op W'))
    (⋀[X.presheaf.obj (op W')]^d (Ω[(X.presheaf.obj (op W'))⁄A]))
  have hs : s ∈ Submodule.span (X.presheaf.obj (op W))
      (Set.range (exteriorPower.ιMulti (X.presheaf.obj (op W)) d (M := (f.kaehlerPresheaf.obj (op W) : Type u)))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hs using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [exteriorRes_exteriorProduct]
      erw [topFormMap_ιMulti]
      congr 1
      all_goals (funext k; exact pmap_eq_map f h (m k))
  | zero =>
      have e0 : emap f d h 0 = 0 := map_zero ((preK f d).map (homOfLE h).op).hom
      rw [e0]
      exact (map_zero (NeronModelInfra.TopFormOrder.topFormMap A A (X.presheaf.obj (op W))
        (X.presheaf.obj (op W')) d)).symm
  | add y z _ _ hy hz =>
      rw [emap_add, hy, hz]
      exact (map_add (NeronModelInfra.TopFormOrder.topFormMap A A (X.presheaf.obj (op W))
        (X.presheaf.obj (op W')) d) y z).symm
  | smul r y _ hy =>
      rw [exteriorRes_smul, hy]
      exact (LinearMap.map_smul (NeronModelInfra.TopFormOrder.topFormMap A A (X.presheaf.obj (op W))
        (X.presheaf.obj (op W')) d) r y).symm

end restr

end TopSectionsNaturality

theorem solution
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U W : X.Opens} (hWU : W ≤ U) :
    letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
    letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    ∀ [IsScalarTower A Γ(X, U) Γ(X, W)] (η : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))),
      (f.topDifferentials d).presheaf.map (homOfLE hWU).op (f.topToSections d U η) =
        f.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A A Γ(X, U) Γ(X, W) d η) := by
  intro _ η
  exact (TopSectionsNaturality.resD_top f d hWU η).trans (congrArg (f.topToSections d W) (TopSectionsNaturality.exteriorRes_eq_topFormMap f d hWU η))
end S_AlgebraicGeometry_Scheme_Hom_map_topToSections_eq_topToSections_topFormMap
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Hom.map_topToSections_eq_topToSections_topFormMap
    {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ)
    {U W : X.Opens} (hWU : W ≤ U) :
    letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
    letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    ∀ [IsScalarTower A Γ(X, U) Γ(X, W)] (η : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))),
      (f.topDifferentials d).presheaf.map (homOfLE hWU).op (f.topToSections d U η) =
        f.topToSections d W (NeronModelInfra.TopFormOrder.topFormMap A A Γ(X, U) Γ(X, W) d η) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_map_topToSections_eq_topToSections_topFormMap.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace TopFormChartCompatibility

theorem exists_ringHom_of_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [Field F] (φ : Spec (CommRingCat.of F) ⟶ X) (hφ : φ.base (IsLocalRing.closedPoint F) ∈ U) :
    ∃ ψ : Γ(X, U) →+* F, Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec = φ := by
  have hr : Set.range φ.base ⊆ Set.range hU.fromSpec.base := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint F)]
    exact hφ
  let θ := IsOpenImmersion.lift hU.fromSpec φ hr
  refine ⟨(Spec.preimage θ).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

theorem ringHom_eq_of_specMap_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [CommRing F] (ψ₁ ψ₂ : Γ(X, U) →+* F)
    (h : Spec.map (CommRingCat.ofHom ψ₁) ≫ hU.fromSpec = Spec.map (CommRingCat.ofHom ψ₂) ≫ hU.fromSpec) :
    ψ₁ = ψ₂ := by
  have h1 : Spec.map (CommRingCat.ofHom ψ₁) = Spec.map (CommRingCat.ofHom ψ₂) := (cancel_mono _).mp h
  exact congrArg (fun f => f.hom) (Spec.map_injective h1)

theorem isScalarTower_sections {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    {U W : X.Opens} (h : W ≤ U) :
    letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
    letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsScalarTower A Γ(X, U) Γ(X, W) := by
  letI := f.sectionsAlgebra U; letI := f.sectionsAlgebra W
  letI : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq' ?_
  have hnat := f.constToPresheaf.naturality (homOfLE h).op

  have := congrArg (fun g => CommRingCat.Hom.hom g) hnat
  simp only [Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp] at this
  exact this

end TopFormChartCompatibility

theorem solution
    {K : Type u} [CommRing K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(g.topDifferentials d, ⊤))
    (F : Type u) [Field F] [Algebra K F]
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁) [Algebra Γ(X, U₁) F]
    (hKU₁ : letI := g.sectionsAlgebra U₁; IsScalarTower K Γ(X, U₁) F)
    (U₂ : X.Opens) (hU₂ : IsAffineOpen U₂) [Algebra Γ(X, U₂) F]
    (hKU₂ : letI := g.sectionsAlgebra U₂; IsScalarTower K Γ(X, U₂) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F)) ≫ hU₂.fromSpec)
    (ω₁ : ⋀[Γ(X, U₁)]^d (g.kaehlerPresheaf.obj (op U₁)))
    (hω₁ : g.topToSections d U₁ ω₁ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (ω₂ : ⋀[Γ(X, U₂)]^d (g.kaehlerPresheaf.obj (op U₂)))
    (hω₂ : g.topToSections d U₂ ω₂ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    letI := g.sectionsAlgebra U₁; letI := g.sectionsAlgebra U₂
    NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) F d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) F d ω₂ := by
  letI i₁ := g.sectionsAlgebra U₁; letI i₂ := g.sectionsAlgebra U₂

  set x : Spec (CommRingCat.of F) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec
    with hxdef
  have hp₁ : x.base (IsLocalRing.closedPoint F) ∈ U₁ := by
    have : x.base (IsLocalRing.closedPoint F) ∈ Set.range hU₁.fromSpec.base :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F))).base (IsLocalRing.closedPoint F), by
        rw [hxdef]; rfl⟩
    rwa [IsAffineOpen.range_fromSpec] at this
  have hp₂ : x.base (IsLocalRing.closedPoint F) ∈ U₂ := by
    have : x.base (IsLocalRing.closedPoint F) ∈ Set.range hU₂.fromSpec.base :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F))).base (IsLocalRing.closedPoint F), by
        rw [hx]; rfl⟩
    rwa [IsAffineOpen.range_fromSpec] at this
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, hWle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x.base (IsLocalRing.closedPoint F) ∈ (U₁ ⊓ U₂ : X.Opens)
      from ⟨hp₁, hp₂⟩) (U₁ ⊓ U₂).2
  have hW₁ : W ≤ U₁ := fun y hy => (hWle hy).1
  have hW₂ : W ≤ U₂ := fun y hy => (hWle hy).2
  obtain ⟨ψ, hψ⟩ := TopFormChartCompatibility.exists_ringHom_of_mem hW x hpW

  have hfac₁ : algebraMap Γ(X, U₁) F = ψ.comp (X.presheaf.map (homOfLE hW₁).op).hom := by
    apply TopFormChartCompatibility.ringHom_eq_of_specMap_comp_fromSpec hU₁
    rw [← hxdef, ← hψ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      hU₁.map_fromSpec hW]
  have hfac₂ : algebraMap Γ(X, U₂) F = ψ.comp (X.presheaf.map (homOfLE hW₂).op).hom := by
    apply TopFormChartCompatibility.ringHom_eq_of_specMap_comp_fromSpec hU₂
    rw [← hx, ← hψ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_hom,
      hU₂.map_fromSpec hW]

  letI iW := g.sectionsAlgebra W
  letI a₁ : Algebra Γ(X, U₁) Γ(X, W) := (X.presheaf.map (homOfLE hW₁).op).hom.toAlgebra
  letI a₂ : Algebra Γ(X, U₂) Γ(X, W) := (X.presheaf.map (homOfLE hW₂).op).hom.toAlgebra
  letI aF : Algebra Γ(X, W) F := ψ.toAlgebra
  haveI t₁ : IsScalarTower K Γ(X, U₁) Γ(X, W) := TopFormChartCompatibility.isScalarTower_sections g hW₁
  haveI t₂ : IsScalarTower K Γ(X, U₂) Γ(X, W) := TopFormChartCompatibility.isScalarTower_sections g hW₂
  haveI s₁ : IsScalarTower Γ(X, U₁) Γ(X, W) F := IsScalarTower.of_algebraMap_eq' hfac₁
  haveI s₂ : IsScalarTower Γ(X, U₂) Γ(X, W) F := IsScalarTower.of_algebraMap_eq' hfac₂
  haveI sK : IsScalarTower K Γ(X, W) F := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq K Γ(X, U₁) F, IsScalarTower.algebraMap_eq Γ(X, U₁) Γ(X, W) F,
      IsScalarTower.algebraMap_eq K Γ(X, U₁) Γ(X, W), RingHom.comp_assoc])

  have hT := Scheme.Hom.topToSections_bijective_of_isAffineOpen g d hW
  have key : NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) Γ(X, W) d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) Γ(X, W) d ω₂ := by
    apply hT.1
    rw [← Scheme.Hom.map_topToSections_eq_topToSections_topFormMap g d hW₁ ω₁,
      ← Scheme.Hom.map_topToSections_eq_topToSections_topFormMap g d hW₂ ω₂, hω₁, hω₂,
      ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have e := congrArg (fun s => NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, W) F d s) key
  try dsimp only at e
  rw [NeronModelInfra.TopFormOrder.topFormMap_topFormMap, NeronModelInfra.TopFormOrder.topFormMap_topFormMap] at e
  exact e
end S_AlgebraicGeometry_Scheme_Hom_topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Scheme.Hom.topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq
    {K : Type u} [CommRing K] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(g.topDifferentials d, ⊤))
    (F : Type u) [Field F] [Algebra K F]
    (U₁ : X.Opens) (hU₁ : IsAffineOpen U₁) [Algebra Γ(X, U₁) F]
    (hKU₁ : letI := g.sectionsAlgebra U₁; IsScalarTower K Γ(X, U₁) F)
    (U₂ : X.Opens) (hU₂ : IsAffineOpen U₂) [Algebra Γ(X, U₂) F]
    (hKU₂ : letI := g.sectionsAlgebra U₂; IsScalarTower K Γ(X, U₂) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₁) F)) ≫ hU₁.fromSpec =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U₂) F)) ≫ hU₂.fromSpec)
    (ω₁ : ⋀[Γ(X, U₁)]^d (g.kaehlerPresheaf.obj (op U₁)))
    (hω₁ : g.topToSections d U₁ ω₁ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω)
    (ω₂ : ⋀[Γ(X, U₂)]^d (g.kaehlerPresheaf.obj (op U₂)))
    (hω₂ : g.topToSections d U₂ ω₂ = (g.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    letI := g.sectionsAlgebra U₁; letI := g.sectionsAlgebra U₂
    NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₁) F d ω₁ =
      NeronModelInfra.TopFormOrder.topFormMap K K Γ(X, U₂) F d ω₂ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq.solution
end
section
namespace FermatProofs.S_NeronModelInfra_ComponentReading_exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_specializes
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace TopFormSpecialization

theorem topToSections_smul {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (d : ℕ) (U : X.Opens) (g : Γ(X, U)) (s : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U))) :
    f.topToSections d U (g • s) = g • f.topToSections d U s := by
  unfold Scheme.Hom.topToSections
  rw [LinearMap.map_smul]
  exact LinearMap.map_smul _ g _

noncomputable def basisKaehlerPresheaf {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (bU : Module.Basis (Fin d) Γ(X, U) Γ(f.kaehler, U)) :
    Module.Basis (Fin d) Γ(X, U) (f.kaehlerPresheaf.obj (op U)) :=
  bU.map (LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hU)).symm

theorem bijective_smul_of_isFrameOn {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (d : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    (ω : Γ(f.topDifferentials d, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (ωU : ⋀[Γ(X, U)]^d (f.kaehlerPresheaf.obj (op U)))
    (hωU : f.topToSections d U ωU = (f.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    Function.Bijective fun g : Γ(X, U) => g • ωU := by
  have hbij := Scheme.Hom.topToSections_bijective_of_isAffineOpen f d hU
  have hfr := hω.bijective (W := U) le_top le_top
  have hcomp : (f.topToSections d U) ∘ (fun g : Γ(X, U) => g • ωU) =
      fun g : Γ(X, U) => g • ((f.topDifferentials d).presheaf.map (homOfLE le_top).op ω : Γ(f.topDifferentials d, U)) := by
    funext g
    simp only [Function.comp_apply, topToSections_smul, hωU]
  have h2 : Function.Bijective ((f.topToSections d U) ∘ (fun g : Γ(X, U) => g • ωU)) := by rw [hcomp]; exact hfr
  exact ⟨fun a b hab => h2.1 (by simp only [Function.comp_apply, hab]),
    fun s => by obtain ⟨g, hg⟩ := h2.2 (f.topToSections d U s); exact ⟨g, hbij.1 hg⟩⟩

theorem smoothOfRelativeDimension_genericFibre_of_chart
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ) [SmoothOfRelativeDimension d gK]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsOpenImmersion e.1] :
    SmoothOfRelativeDimension d (pullback.snd f (specGenericFibreInclusion R K)) := by
  rw [← e.2]
  have : SmoothOfRelativeDimension (0 + d) (e.1 ≫ gK) := inferInstance
  simpa using this

theorem isDomain_stalk_of_smooth {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] (y : Y) : IsDomain (Y.presheaf.stalk y) := by
  let e : Γ(Spec (CommRingCat.of R), ⊤) ≃+* R := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  haveI : IsDomain Γ(Spec (CommRingCat.of R), ⊤) := MulEquiv.isDomain R e.toMulEquiv
  haveI : IsIntegrallyClosed Γ(Spec (CommRingCat.of R), ⊤) := IsIntegrallyClosed.of_equiv e.symm
  exact (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk f y).1

theorem exists_omegaU {K : Type u} [Field K] {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K)) (d : ℕ)
    (ω : Γ(gK.topDifferentials d, ⊤)) (U : XK.Opens) (hU : IsAffineOpen U) :
    ∃ ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)),
      gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω :=
  (Scheme.Hom.topToSections_bijective_of_isAffineOpen gK d hU).2 _

theorem ringHom_ext_of_specMap_comp_fromSpec_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {F : Type u} [CommRing F] (a b : Γ(X, U) →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec = Spec.map (CommRingCat.ofHom b) ≫ hU.fromSpec) : a = b := by
  have h1 : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b) := by
    rw [← cancel_mono hU.fromSpec]; exact h
  have h2 := Spec.map_injective h1
  exact congrArg CommRingCat.Hom.hom h2

theorem specMap_germ_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    Spec.map (X.presheaf.germ U x hx) ≫ hU.fromSpec = X.fromSpecStalk x := by
  change hU.fromSpecStalk hx = _
  exact IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hU hx

end TopFormSpecialization

open TopFormSpecialization in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) :
    ∃ (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
      (w : (T.Y.presheaf.stalk y₁)ˣ) (m : ℤ),
      ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
            T.e).1)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω),
        letI := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by
  classical

  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mpr hϖ
  haveI : IsLocalization.Away ϖ K := NeronModelInfra.isLocalizationAway_of_irreducible K hirr
  haveI : IsOpenImmersion T.e.1 := T.isOpenImmersion
  haveI : Smooth T.f := T.smooth
  haveI : LocallyOfFiniteType T.f := T.locallyOfFiniteType
  haveI := smoothOfRelativeDimension_genericFibre_of_chart K gK d T.f T.e
  haveI : SmoothOfRelativeDimension d T.f := AlgebraicGeometry.smoothOfRelativeDimension_of_smooth_of_genericFibre K T.f d
  haveI : IsLocallyNoetherian T.Y := LocallyOfFiniteType.isLocallyNoetherian T.f
  haveI : IsDomain (T.Y.presheaf.stalk y₁) := isDomain_stalk_of_smooth T.f y₁
  obtain ⟨hϖ0, hϖp⟩ := AlgebraicGeometry.Smooth.algebraMap_stalk_ne_zero_and_isPrime_span_of_apply_eq_closedPoint
    ϖ hϖ T.f y₁ hy₁ halg₁

  obtain ⟨U₀, hyU₀, eΩ, hbasis⟩ :=
    AlgebraicGeometry.Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension T.f d y₁
  obtain ⟨W', hWaff, hyW, hWU₀⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.Y.isBasis_affineOpens) hyU₀
  let W : T.Y.Opens := W'
  have hW : IsAffineOpen W := hWaff
  change y₁ ∈ W at hyW
  change W ≤ U₀ at hWU₀
  have hβ₀ := hbasis W hWU₀ hW
  cases hβ₀ with
  | intro β₀ _ =>
  letI algRW : Algebra R Γ(T.Y, W) := T.f.sectionsAlgebra W
  let β : Module.Basis (Fin d) Γ(T.Y, W) (T.f.kaehlerPresheaf.obj (op W)) := basisKaehlerPresheaf T.f d hW β₀

  let fstT := pullback.fst T.f (specGenericFibreInclusion R K)
  let sndT := pullback.snd T.f (specGenericFibreInclusion R K)
  let WK : (pullback T.f (specGenericFibreInclusion R K)).Opens := fstT ⁻¹ᵁ W
  have hPB : IsPullback fstT sndT T.f (Spec.map (CommRingCat.ofHom (algebraMap R K))) := IsPullback.of_hasPullback _ _
  obtain ⟨hWK, hpush⟩ :=
    AlgebraicGeometry.Scheme.Hom.isAffineOpen_preimage_and_isPushout_of_isPullback T.f sndT fstT hPB W hW

  let U₂ : XK.Opens := T.e.1 ''ᵁ WK
  have hU₂ : IsAffineOpen U₂ := hWK.image_of_isOpenImmersion T.e.1

  letI algKB' : Algebra K Γ(XK, U₂) := gK.sectionsAlgebra U₂
  let eApp : Γ(XK, U₂) ≅ Γ(pullback T.f (specGenericFibreInclusion R K), WK) := T.e.1.appIso WK
  letI algBB' : Algebra Γ(T.Y, W) Γ(XK, U₂) := ((fstT.appLE W WK le_rfl) ≫ eApp.inv).hom.toAlgebra
  letI algRB' : Algebra R Γ(XK, U₂) := ((algebraMap K Γ(XK, U₂)).comp (algebraMap R K)).toAlgebra
  haveI towRKB' : IsScalarTower R K Γ(XK, U₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  letI obj46 : Algebra K Γ(pullback T.f (specGenericFibreInclusion R K), WK) := sndT.sectionsAlgebra WK
  letI obj44 : Algebra Γ(T.Y, W) Γ(pullback T.f (specGenericFibreInclusion R K), WK) :=
    (fstT.appLE W WK le_rfl).hom.toAlgebra
  letI obj47 : Algebra R Γ(pullback T.f (specGenericFibreInclusion R K), WK) :=
    ((algebraMap K Γ(pullback T.f (specGenericFibreInclusion R K), WK)).comp (algebraMap R K)).toAlgebra
  haveI towRKWK : IsScalarTower R K Γ(pullback T.f (specGenericFibreInclusion R K), WK) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  have hRW : algebraMap R Γ(T.Y, W) = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ T.f.appLE ⊤ W le_top).hom := rfl
  have hKWK : algebraMap K Γ(pullback T.f (specGenericFibreInclusion R K), WK) =
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sndT.appLE ⊤ WK le_top).hom := rfl
  have hcompWK : (algebraMap Γ(T.Y, W) Γ(pullback T.f (specGenericFibreInclusion R K), WK)).comp
      (algebraMap R Γ(T.Y, W)) =
      (algebraMap K Γ(pullback T.f (specGenericFibreInclusion R K), WK)).comp (algebraMap R K) := by
    rw [hRW, hKWK]
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ T.f.appLE ⊤ W le_top ≫ fstT.appLE W WK le_rfl).hom =
      (CommRingCat.ofHom (algebraMap R K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sndT.appLE ⊤ WK le_top).hom
    congr 1
    rw [Scheme.Hom.appLE_comp_appLE, ← Category.assoc (CommRingCat.ofHom (algebraMap R K)),
      Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    congr 1
    change (fstT ≫ T.f).appLE ⊤ WK _ = (Spec.map (CommRingCat.ofHom (algebraMap R K))).appTop ≫ sndT.appLE ⊤ WK le_top
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact pullback.condition
  haveI towRBWK : IsScalarTower R Γ(T.Y, W) Γ(pullback T.f (specGenericFibreInclusion R K), WK) :=
    IsScalarTower.of_algebraMap_eq' hcompWK.symm

  have hKU₂ : algebraMap K Γ(XK, U₂) = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ U₂ le_top).hom := rfl
  have hgKapp : gK.appLE ⊤ U₂ le_top = sndT.appLE ⊤ WK le_top ≫ eApp.inv := by
    rw [Iso.eq_comp_inv]
    change gK.appLE ⊤ U₂ le_top ≫ (T.e.1.appIso WK).hom = sndT.appLE ⊤ WK le_top
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    have h2 : T.e.1 ≫ gK = sndT := T.e.2
    simp only [h2]
  haveI towRBB' : IsScalarTower R Γ(T.Y, W) Γ(XK, U₂) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change (algebraMap K Γ(XK, U₂)).comp (algebraMap R K) =
      (eApp.inv.hom.comp (algebraMap Γ(T.Y, W) Γ(pullback T.f (specGenericFibreInclusion R K), WK))).comp
        (algebraMap R Γ(T.Y, W))
    rw [RingHom.comp_assoc, hcompWK, ← RingHom.comp_assoc]
    congr 1
    rw [hKU₂, hKWK, hgKapp]; rfl

  have hpo : Algebra.IsPushout R K Γ(T.Y, W) Γ(pullback T.f (specGenericFibreInclusion R K), WK) := hpush
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid Γ(T.Y, W) (Submonoid.powers ϖ))
      Γ(pullback T.f (specGenericFibreInclusion R K), WK) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers ϖ) K).mpr hpo.symm
  let eAlg : Γ(pullback T.f (specGenericFibreInclusion R K), WK) ≃ₐ[Γ(T.Y, W)] Γ(XK, U₂) :=
    AlgEquiv.ofRingEquiv (f := eApp.symm.commRingCatIsoToRingEquiv) (fun x => rfl)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Γ(T.Y, W) (Submonoid.powers ϖ)) Γ(XK, U₂) :=
    IsLocalization.isLocalization_of_algEquiv _ eAlg
  haveI hAway : IsLocalization.Away (algebraMap R Γ(T.Y, W) ϖ) Γ(XK, U₂) := by
    have hsub : Algebra.algebraMapSubmonoid Γ(T.Y, W) (Submonoid.powers ϖ) =
        Submonoid.powers (algebraMap R Γ(T.Y, W) ϖ) := Submonoid.map_powers _ _
    unfold IsLocalization.Away
    rw [← hsub]; infer_instance

  have hωU₂' := exists_omegaU gK d ω U₂ hU₂
  cases hωU₂' with
  | intro ωU₂ hωU₂ =>
  have hbij := bijective_smul_of_isFrameOn gK d hU₂ ω hω ωU₂ hωU₂
  have hspan : Submodule.span Γ(XK, U₂) {ωU₂} = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro s
    obtain ⟨g, hg⟩ := hbij.2 s
    rw [Submodule.mem_span_singleton]
    exact ⟨g, hg⟩

  letI algWO : Algebra Γ(T.Y, W) (T.Y.presheaf.stalk y₁) := (T.Y.presheaf.germ W y₁ hyW).hom.toAlgebra
  haveI hlocO : IsLocalization.AtPrime (T.Y.presheaf.stalk y₁) (hW.primeIdealOf ⟨y₁, hyW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨y₁, hyW⟩
  have htowO : (algebraMap Γ(T.Y, W) (T.Y.presheaf.stalk y₁)).comp (algebraMap R Γ(T.Y, W)) =
      algebraMap R (T.Y.presheaf.stalk y₁) := by
    have h1 : Spec.map (CommRingCat.ofHom ((algebraMap Γ(T.Y, W) (T.Y.presheaf.stalk y₁)).comp
        (algebraMap R Γ(T.Y, W)))) = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))) := by
      rw [← halg₁]
      change Spec.map (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ T.f.appLE ⊤ W le_top) ≫
        T.Y.presheaf.germ W y₁ hyW) = _
      rw [Spec.map_comp, Spec.map_comp]
      have h2 : Spec.map (T.f.appLE ⊤ W le_top) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv =
          hW.fromSpec ≫ T.f := by
        rw [← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
        exact IsAffineOpen.SpecMap_appLE_fromSpec T.f (isAffineOpen_top _) hW le_top
      rw [h2, ← Category.assoc, specMap_germ_comp_fromSpec hW y₁ hyW]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  haveI : IsScalarTower R Γ(T.Y, W) (T.Y.presheaf.stalk y₁) := IsScalarTower.of_algebraMap_eq' htowO.symm

  have hcore := NeronModelInfra.TopFormOrder.exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_span_singleton_eq_top
    R K Γ(T.Y, W) Γ(XK, U₂) (T.Y.presheaf.stalk y₁) ϖ d β ωU₂ hspan
    (hW.primeIdealOf ⟨y₁, hyW⟩).asIdeal.primeCompl hϖ0 hϖp
  rcases hcore with ⟨b', w, m, -, hF⟩
  refine ⟨b', w, m, ?_⟩
  intro F _ _ _ _ _ _ U hU _ hKU hx ωU hωU

  let pG := NeronModelInfra.pointGenericFibre (K := K) (K' := F)
    (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f)
  have hpG_fst : pG.1 ≫ fstT = Spec.map (CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk y₁) F)) ≫
      T.Y.fromSpecStalk y₁ := NeronModelInfra.pointGenericFibre_coe_comp_fst _
  have hrangeW : ∀ z, fstT.base (pG.1.base z) ∈ W := by
    intro z
    rw [← Scheme.Hom.comp_apply, hpG_fst, Scheme.Hom.comp_apply]
    have hz : (T.Y.fromSpecStalk y₁).base
        ((Spec.map (CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk y₁) F))).base z) ∈
        Set.range (T.Y.fromSpecStalk y₁).base := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hz
    exact hz.mem_open W.2 hyW
  have hrange : Set.range (pG.1 ≫ T.e.1).base ⊆ Set.range U₂.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact ⟨pG.1.base z, hrangeW z, rfl⟩
  let xU := IsOpenImmersion.lift U₂.ι (pG.1 ≫ T.e.1) hrange
  have hxU_fac : xU ≫ U₂.ι = pG.1 ≫ T.e.1 := IsOpenImmersion.lift_fac _ _ _
  let φ : Γ(XK, U₂) ⟶ CommRingCat.of F := Spec.homEquiv (xU ≫ hU₂.isoSpec.hom)
  have hφ : Spec.map φ = xU ≫ hU₂.isoSpec.hom := Spec.homEquiv.symm_apply_apply (xU ≫ hU₂.isoSpec.hom)
  letI algB'F : Algebra Γ(XK, U₂) F := φ.hom.toAlgebra
  have hφ' : CommRingCat.ofHom (algebraMap Γ(XK, U₂) F) = φ := rfl
  have hx₂ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U₂) F)) ≫ hU₂.fromSpec = pG.1 ≫ T.e.1 := by
    rw [hφ', hφ, Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, hxU_fac]
  have hxF2 : (pG.1 ≫ T.e.1) ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    (NeronModelInfra.schemeHomOverComp pG T.e).2

  have keyK : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ gK.appLE ⊤ U₂ le_top ≫ φ =
      CommRingCat.ofHom (algebraMap K F) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← hxF2, ← hx₂, hφ']
    simp only [Category.assoc]
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec gK (isAffineOpen_top _) hU₂ le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  have ecompK : (algebraMap Γ(XK, U₂) F).comp (algebraMap K Γ(XK, U₂)) = algebraMap K F := by
    have h := congrArg CommRingCat.Hom.hom keyK
    rw [hKU₂]
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h
    exact h
  haveI towKB'F : IsScalarTower K Γ(XK, U₂) F := IsScalarTower.of_algebraMap_eq' ecompK.symm

  letI algWF : Algebra Γ(T.Y, W) F :=
    ((algebraMap (T.Y.presheaf.stalk y₁) F).comp (algebraMap Γ(T.Y, W) (T.Y.presheaf.stalk y₁))).toAlgebra
  haveI : IsScalarTower Γ(T.Y, W) (T.Y.presheaf.stalk y₁) F := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R Γ(T.Y, W) F := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change algebraMap R F = ((algebraMap (T.Y.presheaf.stalk y₁) F).comp
      (algebraMap Γ(T.Y, W) (T.Y.presheaf.stalk y₁))).comp (algebraMap R Γ(T.Y, W))
    rw [RingHom.comp_assoc, htowO, ← IsScalarTower.algebraMap_eq]

  have hSpecApp : Spec.map eApp.inv ≫ hWK.fromSpec ≫ T.e.1 = hU₂.fromSpec := by
    have h1 : Spec.map eApp.hom ≫ hU₂.fromSpec = hWK.fromSpec ≫ T.e.1 := by
      change Spec.map (T.e.1.appIso WK).hom ≫ hU₂.fromSpec = _
      rw [Scheme.Hom.appIso_hom']
      exact IsAffineOpen.SpecMap_appLE_fromSpec T.e.1 hU₂ hWK _
    rw [← h1, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have keyW : (algebraMap Γ(XK, U₂) F).comp (algebraMap Γ(T.Y, W) Γ(XK, U₂)) = algebraMap Γ(T.Y, W) F := by
    apply ringHom_ext_of_specMap_comp_fromSpec_eq hW
    change Spec.map ((fstT.appLE W WK le_rfl ≫ eApp.inv) ≫ φ) ≫ hW.fromSpec =
      Spec.map (T.Y.presheaf.germ W y₁ hyW ≫ CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk y₁) F)) ≫ hW.fromSpec
    rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Category.assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec fstT hW hWK le_rfl, specMap_germ_comp_fromSpec hW y₁ hyW, ← hpG_fst]
    have h3 : Spec.map φ ≫ Spec.map eApp.inv ≫ hWK.fromSpec = pG.1 := by
      rw [← cancel_mono T.e.1]
      simp only [Category.assoc]
      rw [hSpecApp, ← hφ', hx₂]
    rw [← h3]
    simp only [Category.assoc]
  haveI : IsScalarTower Γ(T.Y, W) Γ(XK, U₂) F := IsScalarTower.of_algebraMap_eq' keyW.symm

  have hmain := hF F
  rw [← hmain]
  exact AlgebraicGeometry.Scheme.Hom.topFormMap_eq_topFormMap_of_specMap_comp_fromSpec_eq gK d ω F U hU hKU U₂ hU₂
    towKB'F (hx.trans hx₂.symm) ωU hωU ωU₂ hωU₂
end
end S_NeronModelInfra_ComponentReading_exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_specializes
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.ComponentReading.exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) :
    ∃ (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
      (w : (T.Y.presheaf.stalk y₁)ˣ) (m : ℤ),
      ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
            T.e).1)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω),
        letI := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by p2m_exact_reverting @_root_.FermatProofs.S_NeronModelInfra_ComponentReading_exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_specializes.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_isLocalization_atPrime_stalk_of_specializes

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

theorem solution
    {X : Scheme.{u}} {x y : ↥X} (h : y ⤳ x) :
    letI : Algebra ↑(X.presheaf.stalk x) ↑(X.presheaf.stalk y) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime ↑(X.presheaf.stalk y)
      (Ideal.comap (X.presheaf.stalkSpecializes h).hom (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk y))) := by
  classical
  letI instA : Algebra ↑(X.presheaf.stalk x) ↑(X.presheaf.stalk y) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have halg : ∀ a, algebraMap ↑(X.presheaf.stalk x) ↑(X.presheaf.stalk y) a = (X.presheaf.stalkSpecializes h).hom a := fun a => rfl

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hyU : y ∈ U := h.mem_open U.2 hxU

  letI algX := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  letI algY := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyU⟩ : U)
  have hLx := hU.isLocalization_stalk ⟨x, hxU⟩
  have halgX : ∀ r, algebraMap ↑(X.presheaf.obj (Opposite.op U)) ↑(X.presheaf.stalk x) r = (X.presheaf.germ U x hxU).hom r := fun r => rfl
  have halgY : ∀ r, algebraMap ↑(X.presheaf.obj (Opposite.op U)) ↑(X.presheaf.stalk y) r = (X.presheaf.germ U y hyU).hom r := fun r => rfl
  have hLy := hU.isLocalization_stalk ⟨y, hyU⟩
  have hgerm : ∀ r : ↑(X.presheaf.obj (Opposite.op U)),
      (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ U x hxU).hom r) = (X.presheaf.germ U y hyU).hom r := by
    intro r
    exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hxU h r

  have hunit : ∀ s : ↑(X.presheaf.stalk x),
      s ∈ (Ideal.comap (X.presheaf.stalkSpecializes h).hom (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk y))).primeCompl ↔
        IsUnit ((X.presheaf.stalkSpecializes h).hom s) := by
    intro s
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  show IsLocalization _ _
  rw [isLocalization_iff]
  refine ⟨fun s => (hunit s.1).mp s.2, fun z => ?_, fun {a b} hab => ?_⟩
  ·
    obtain ⟨⟨a₀, s₀⟩, e⟩ := IsLocalization.surj (M := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl) z
    have hs₀ : IsUnit ((X.presheaf.germ U y hyU).hom s₀) :=
      IsLocalization.map_units (M := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl) (X.presheaf.stalk y) s₀
    refine ⟨⟨(X.presheaf.germ U x hxU).hom a₀, ⟨(X.presheaf.germ U x hxU).hom s₀, (hunit _).mpr (by rw [hgerm]; exact hs₀)⟩⟩, ?_⟩
    simp only [halg, hgerm]
    simpa only [halgY] using e
  ·
    obtain ⟨⟨a₀, ua⟩, ea⟩ := IsLocalization.surj (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) a
    obtain ⟨⟨b₀, ub⟩, eb⟩ := IsLocalization.surj (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) b
    have hua : IsUnit ((X.presheaf.germ U x hxU).hom ua) :=
      IsLocalization.map_units (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) (X.presheaf.stalk x) ua
    have hub : IsUnit ((X.presheaf.germ U x hxU).hom ub) :=
      IsLocalization.map_units (M := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl) (X.presheaf.stalk x) ub
    simp only [halgX] at ea eb

    have key : (X.presheaf.germ U y hyU).hom (a₀ * ub) = (X.presheaf.germ U y hyU).hom (b₀ * ua) := by
      rw [map_mul, map_mul, ← hgerm, ← hgerm, ← hgerm, ← hgerm, ← ea, ← eb]
      rw [map_mul, map_mul, ← halg a, ← halg b, hab]
      ring
    have key' : algebraMap ↑(X.presheaf.obj (Opposite.op U)) ↑(X.presheaf.stalk y) (a₀ * ub) =
        algebraMap ↑(X.presheaf.obj (Opposite.op U)) ↑(X.presheaf.stalk y) (b₀ * ua) := key
    obtain ⟨⟨c₀, hc₀⟩, ec⟩ := (IsLocalization.eq_iff_exists (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl (X.presheaf.stalk y)).mp key'
    have hc₀u : IsUnit ((X.presheaf.germ U y hyU).hom c₀) :=
      IsLocalization.map_units (M := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl) (X.presheaf.stalk y) ⟨c₀, hc₀⟩
    refine ⟨⟨(X.presheaf.germ U x hxU).hom c₀ * (X.presheaf.germ U x hxU).hom ua * (X.presheaf.germ U x hxU).hom ub,
      (hunit _).mpr ?_⟩, ?_⟩
    · rw [map_mul, map_mul, hgerm, hgerm, hgerm]
      exact (hc₀u.mul (by rw [← hgerm]; exact hua.map _)).mul (by rw [← hgerm]; exact hub.map _)
    ·
      simp only
      have ec' := congrArg (X.presheaf.germ U x hxU).hom ec
      simp only [map_mul] at ec'
      calc (X.presheaf.germ U x hxU).hom c₀ * (X.presheaf.germ U x hxU).hom ua * (X.presheaf.germ U x hxU).hom ub * a
          = (X.presheaf.germ U x hxU).hom c₀ * ((a * (X.presheaf.germ U x hxU).hom ua) * (X.presheaf.germ U x hxU).hom ub) := by ring
        _ = (X.presheaf.germ U x hxU).hom c₀ * ((X.presheaf.germ U x hxU).hom a₀ * (X.presheaf.germ U x hxU).hom ub) := by rw [ea]
        _ = (X.presheaf.germ U x hxU).hom c₀ * ((X.presheaf.germ U x hxU).hom b₀ * (X.presheaf.germ U x hxU).hom ua) := by
              rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ec]
        _ = (X.presheaf.germ U x hxU).hom c₀ * ((b * (X.presheaf.germ U x hxU).hom ub) * (X.presheaf.germ U x hxU).hom ua) := by rw [eb]
        _ = (X.presheaf.germ U x hxU).hom c₀ * (X.presheaf.germ U x hxU).hom ua * (X.presheaf.germ U x hxU).hom ub * b := by ring
end S_AlgebraicGeometry_Scheme_isLocalization_atPrime_stalk_of_specializes
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

theorem AlgebraicGeometry.Scheme.isLocalization_atPrime_stalk_of_specializes
    {X : Scheme.{u}} {x y : ↥X} (h : y ⤳ x) :
    letI : Algebra ↑(X.presheaf.stalk x) ↑(X.presheaf.stalk y) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime ↑(X.presheaf.stalk y)
      (Ideal.comap (X.presheaf.stalkSpecializes h).hom (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk y))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isLocalization_atPrime_stalk_of_specializes.solution
end
section
namespace FermatProofs.S_NeronModelInfra_ComponentReading_eq_n_of_forall_topFormMap_eq_mul_zpow_smul
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace StalkSpecializesAlgebraMap

theorem comp_algebraMap_eq_of_specializes {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of R)) {y y₁ : Y} (h : y ⤳ y₁)
    [Algebra R (Y.presheaf.stalk y₁)] [Algebra R (Y.presheaf.stalk y)]
    (halg₁ : Y.fromSpecStalk y₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y₁))))
    (halg : Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)))) :
    (Y.presheaf.stalkSpecializes h).hom.comp (algebraMap R (Y.presheaf.stalk y₁)) =
      algebraMap R (Y.presheaf.stalk y) := by
  have key : CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y₁)) ≫ Y.presheaf.stalkSpecializes h =
      CommRingCat.ofHom (algebraMap R (Y.presheaf.stalk y)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← halg, ← halg₁, ← Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have := congrArg CommRingCat.Hom.hom key
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using this

end StalkSpecializesAlgebraMap

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))))
    (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
    (w : (T.Y.presheaf.stalk y₁)ˣ) (m : ℤ)
    (h : ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
            T.e).1)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω),
        letI := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b')) :
    m = T.n := by
  classical

  letI algRO : Algebra R (T.Y.presheaf.stalk T.y) := T.algebra
  letI algKF : Algebra K (FractionRing (T.Y.presheaf.stalk T.y)) := T.algebraK
  haveI towRKF : IsScalarTower R K (FractionRing (T.Y.presheaf.stalk T.y)) := T.isScalarTower

  letI algO₁O : Algebra (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y) :=
    (T.Y.presheaf.stalkSpecializes hgen).hom.toAlgebra
  have hcomp := StalkSpecializesAlgebraMap.comp_algebraMap_eq_of_specializes T.f hgen halg₁ T.halg
  haveI towRO₁O : IsScalarTower R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y) :=
    IsScalarTower.of_algebraMap_eq' hcomp.symm

  haveI towO₁OF : IsScalarTower (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)
      (FractionRing (T.Y.presheaf.stalk T.y)) := inferInstance
  haveI towRO₁F : IsScalarTower R (T.Y.presheaf.stalk y₁) (FractionRing (T.Y.presheaf.stalk T.y)) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    rw [IsScalarTower.algebraMap_apply (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)
        (FractionRing (T.Y.presheaf.stalk T.y)),
      IsScalarTower.algebraMap_apply R (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)),
      ← IsScalarTower.algebraMap_apply R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)]

  haveI hdom₁ : IsDomain (T.Y.presheaf.stalk y₁) :=
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R T.f y₁).1
  haveI hlocO := AlgebraicGeometry.Scheme.isLocalization_atPrime_stalk_of_specializes (X := T.Y) hgen
  let P : Ideal (T.Y.presheaf.stalk y₁) :=
    Ideal.comap (T.Y.presheaf.stalkSpecializes hgen).hom (IsLocalRing.maximalIdeal (T.Y.presheaf.stalk T.y))
  haveI hfrac₁ : IsFractionRing (T.Y.presheaf.stalk y₁) (FractionRing (T.Y.presheaf.stalk T.y)) := by
    have h1 := IsLocalization.localization_localization_isLocalization_of_has_all_units
      (R := T.Y.presheaf.stalk y₁) P.primeCompl (S := T.Y.presheaf.stalk T.y)
      (nonZeroDivisors (T.Y.presheaf.stalk T.y)) (FractionRing (T.Y.presheaf.stalk T.y))
      (fun x hx => hx.mem_nonZeroDivisors)
    have hinj : Function.Injective (algebraMap (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)) :=
      IsLocalization.injective (T.Y.presheaf.stalk T.y) (M := P.primeCompl)
        (le_nonZeroDivisors_of_noZeroDivisors fun h0 => h0 P.zero_mem)
    have heq : (nonZeroDivisors (T.Y.presheaf.stalk T.y)).comap
        (algebraMap (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)) = nonZeroDivisors (T.Y.presheaf.stalk y₁) :=
      le_antisymm (comap_nonZeroDivisors_le_of_injective hinj)
        (IsLocalization.nonZeroDivisors_le_comap (M := P.primeCompl) (S := T.Y.presheaf.stalk T.y))
    show IsLocalization (nonZeroDivisors (T.Y.presheaf.stalk y₁)) (FractionRing (T.Y.presheaf.stalk T.y))
    rw [← heq]; exact h1

  have hpt : (NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (T.Y.presheaf.stalk T.y))
        (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f)).1 =
      (NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (T.Y.presheaf.stalk T.y))
        (⟨T.Y.fromSpecStalk T.y, T.halg⟩ :
          SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk T.y)))) T.f)).1 := by
    apply pullback.hom_ext
    · rw [NeronModelInfra.pointGenericFibre_coe_comp_fst, NeronModelInfra.pointGenericFibre_coe_comp_fst]
      show Spec.map (CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk y₁) (FractionRing (T.Y.presheaf.stalk T.y)))) ≫
          T.Y.fromSpecStalk y₁ =
        Spec.map (CommRingCat.ofHom (algebraMap (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)))) ≫
          T.Y.fromSpecStalk T.y
      rw [IsScalarTower.algebraMap_eq (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)
          (FractionRing (T.Y.presheaf.stalk T.y)), CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      congr 1
      exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk hgen
    · rw [NeronModelInfra.pointGenericFibre_coe_comp_snd, NeronModelInfra.pointGenericFibre_coe_comp_snd]
  letI algUF : Algebra Γ(XK, T.U) (FractionRing (T.Y.presheaf.stalk T.y)) := T.algebraU
  letI algKU : Algebra K Γ(XK, T.U) := gK.sectionsAlgebra T.U
  haveI towKUF : IsScalarTower K Γ(XK, T.U) (FractionRing (T.Y.presheaf.stalk T.y)) := T.isScalarTowerU
  have hx₁ : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, T.U) (FractionRing (T.Y.presheaf.stalk T.y)))) ≫
      T.hU.fromSpec =
      (NeronModelInfra.schemeHomOverComp
        (NeronModelInfra.pointGenericFibre (K := K) (K' := FractionRing (T.Y.presheaf.stalk T.y))
          (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
        T.e).1 := by
    rw [T.hx]
    show (NeronModelInfra.pointGenericFibre _).1 ≫ T.e.1 = (NeronModelInfra.pointGenericFibre _).1 ≫ T.e.1
    rw [hpt]

  have hσ := h (FractionRing (T.Y.presheaf.stalk T.y)) T.U T.hU T.isScalarTowerU hx₁ T.ωU T.hωU

  obtain ⟨_, _, hlh, hidx⟩ := NeronModelInfra.isIndexOneExtension_stalk_of_smooth_of_forall_specializes
    T.f T.y T.hy T.hmax T.halg

  obtain ⟨hle, hiff⟩ :=
    NeronModelInfra.TopFormOrder.le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
      R K (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y))
      ϖ hϖ hidx.map_maximalIdeal d b' T.b m w _ hσ

  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)) := by
    haveI : IsLocalizedModule P.primeCompl
        (KaehlerDifferential.map R R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)) :=
      KaehlerDifferential.isLocalizedModule_map R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y) P.primeCompl
    have hbc := IsLocalizedModule.isBaseChange P.primeCompl (T.Y.presheaf.stalk T.y)
      (KaehlerDifferential.map R R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y))
    have heqv : ∀ x, KaehlerDifferential.mapBaseChange R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y) x =
        hbc.equiv x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul s y => rw [KaehlerDifferential.mapBaseChange_tmul, IsBaseChange.equiv_tmul]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have : ⇑(KaehlerDifferential.mapBaseChange R (T.Y.presheaf.stalk y₁) (T.Y.presheaf.stalk T.y)) = ⇑hbc.equiv :=
      funext heqv
    rw [this]; exact hbc.equiv.bijective
  have hord := hiff.mpr hbij

  obtain ⟨hρ0, -⟩ := NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq
    R K (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) d T.b
  obtain ⟨-, hordsmul⟩ := NeronModelInfra.TopFormOrder.integralTopForms_eq_span_and_ord_smul_of_basis
    R K (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) d T.b
  have hTa := hordsmul T.a T.ha0 hρ0
  rw [← T.ha] at hTa
  rw [hTa] at hord
  show m = TopFormOrder.addOrd (T.Y.presheaf.stalk T.y) (FractionRing (T.Y.presheaf.stalk T.y)) T.a
  exact hord.symm
end S_NeronModelInfra_ComponentReading_eq_n_of_forall_topFormMap_eq_mul_zpow_smul
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry open NeronModelInfra hiding isIndexOneExtension_stalk_of_smooth_of_forall_specializes open GoodReductionJacobian

universe u

theorem NeronModelInfra.ComponentReading.eq_n_of_forall_topFormMap_eq_mul_zpow_smul
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))))
    (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
    (w : (T.Y.presheaf.stalk y₁)ˣ) (m : ℤ)
    (h : ∀ (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
        [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
        (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
        (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
        (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
          (schemeHomOverComp
            (pointGenericFibre (K := K) (K' := F)
              (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
                SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
            T.e).1)
        (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
        (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω),
        letI := gK.sectionsAlgebra U
        TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
          (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
              algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ m) •
            TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
              (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b')) :
    m = T.n := by p2m_exact_reverting @_root_.FermatProofs.S_NeronModelInfra_ComponentReading_eq_n_of_forall_topFormMap_eq_mul_zpow_smul.solution
end
section
namespace FermatProofs.S_NeronModelInfra_ComponentReading_exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))))
    (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
    [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
    (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
    (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
      (schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
        T.e).1)
    (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
    (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    ∃ (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
      (w : (T.Y.presheaf.stalk y₁)ˣ),
      letI := gK.sectionsAlgebra U
      TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
        (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
            algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ T.n) •
          TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
            (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by
  obtain ⟨b', w, m, h⟩ :=
    NeronModelInfra.ComponentReading.exists_basis_units_int_forall_topFormMap_eq_mul_zpow_smul_of_specializes
      ϖ hϖ K hω T y₁ hy₁ hgen halg₁
  have hm : m = T.n :=
    NeronModelInfra.ComponentReading.eq_n_of_forall_topFormMap_eq_mul_zpow_smul ϖ hϖ K hω T y₁ hy₁ hgen halg₁ b' w m h
  exact ⟨b', w, hm ▸ h F U hU hKU hx ωU hωU⟩
end S_NeronModelInfra_ComponentReading_exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.ComponentReading.exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (ϖ : R) (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ})
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    {d : ℕ} [SmoothOfRelativeDimension d gK]
    {ω : Γ(gK.topDifferentials d, ⊤)} (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (T : ComponentReading R K gK d ω)
    (y₁ : ↥T.Y) (hy₁ : T.f.base y₁ = IsLocalRing.closedPoint R) (hgen : T.y ⤳ y₁)
    [Algebra R (T.Y.presheaf.stalk y₁)]
    (halg₁ : T.Y.fromSpecStalk y₁ ≫ T.f = Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁))))
    (F : Type u) [Field F] [Algebra (T.Y.presheaf.stalk y₁) F] [Algebra R F] [Algebra K F]
    [IsScalarTower R (T.Y.presheaf.stalk y₁) F] [IsScalarTower R K F]
    (U : XK.Opens) (hU : IsAffineOpen U) [Algebra Γ(XK, U) F]
    (hKU : letI := gK.sectionsAlgebra U; IsScalarTower K Γ(XK, U) F)
    (hx : Spec.map (CommRingCat.ofHom (algebraMap Γ(XK, U) F)) ≫ hU.fromSpec =
      (schemeHomOverComp
        (pointGenericFibre (K := K) (K' := F)
          (⟨T.Y.fromSpecStalk y₁, halg₁⟩ :
            SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R (T.Y.presheaf.stalk y₁)))) T.f))
        T.e).1)
    (ωU : ⋀[Γ(XK, U)]^d (gK.kaehlerPresheaf.obj (op U)))
    (hωU : gK.topToSections d U ωU = (gK.topDifferentials d).presheaf.map (homOfLE le_top).op ω) :
    ∃ (b' : Module.Basis (Fin d) (T.Y.presheaf.stalk y₁) (Ω[(T.Y.presheaf.stalk y₁)⁄R]))
      (w : (T.Y.presheaf.stalk y₁)ˣ),
      letI := gK.sectionsAlgebra U
      TopFormOrder.topFormMap K K Γ(XK, U) F d ωU =
        (algebraMap (T.Y.presheaf.stalk y₁) F (w : (T.Y.presheaf.stalk y₁)) *
            algebraMap (T.Y.presheaf.stalk y₁) F (algebraMap R (T.Y.presheaf.stalk y₁) ϖ) ^ T.n) •
          TopFormOrder.topFormMap R K (T.Y.presheaf.stalk y₁) F d
            (exteriorPower.ιMulti (T.Y.presheaf.stalk y₁) d b') := by p2m_exact_reverting @_root_.FermatProofs.S_NeronModelInfra_ComponentReading_exists_basis_units_topFormMap_eq_mul_zpow_smul_of_specializes.solution
end
