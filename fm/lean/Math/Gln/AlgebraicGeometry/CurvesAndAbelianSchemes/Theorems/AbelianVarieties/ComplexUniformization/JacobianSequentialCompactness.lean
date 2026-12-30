import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannSurface.LocalParameter
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannSurface.FiniteLocalParameterCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfSeparableTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CurveModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProperCurve.CurveModelFunctionField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.SectionValueAtPlace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.OpenComplementFinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.PullbackAffineSectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianGenerationBySmoothCurves
section
namespace FermatProofs.S_AlgebraicCurve_Place_exists_strictMono_forall_tendsto_evalAt_complex
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
attribute [-simp] ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

set_option autoImplicit false

noncomputable section

open AlgebraicCurve Filter Set Metric Topology

namespace SeqPlacesComplexValues

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem evalAt_zero (v : Place K F) : v.evalAt (0 : F) = 0 := by
  rw [v.evalAt_of_mem (zero_mem _)]
  have h0 : (⟨(0 : F), zero_mem _⟩ : v.toValuationSubring) = 0 := rfl
  rw [h0, map_zero, ← map_zero (algebraMap K v.ResidueField), v.residueInv_algebraMap]

theorem exists_ord_eq_one (v : Place K F) : ∃ t : F, v.ord t = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  exact ⟨(π : F), v.ord_coe_irreducible hπ⟩

end SeqPlacesComplexValues

open SeqPlacesComplexValues in
theorem solution
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] (w : ℕ → Place ℂ F) :
    ∃ (v : Place ℂ F) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : F, 0 ≤ v.ord f →
        (∀ᶠ n in Filter.atTop, 0 ≤ (w (φ n)).ord f) ∧
        Filter.Tendsto (fun n => (w (φ n)).evalAt f) Filter.atTop (𝓝 (v.evalAt f)) := by
  classical

  choose t ht using fun v : Place ℂ F => exists_ord_eq_one v
  choose ρ γ hρ hγ0 hγt hγ using fun v : Place ℂ F =>
    AlgebraicCurve.Place.exists_localParam_meromorphicOrderAt_evalAt_eq_ord_complex
      F hfg v (t v) (ht v)

  obtain ⟨S, r, hr, hcov⟩ :=
    AlgebraicCurve.Place.exists_finset_forall_exists_localParam_eq_complex
      F hfg ρ γ t hρ hγ0 hγt hγ

  choose vn hvnS zn hzn hγeq using fun n : ℕ => hcov (w n)

  obtain ⟨⟨v₀, hv₀S⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun n : ℕ => (⟨vn n, hvnS n⟩ : (S : Set (Place ℂ F))))
  have hfreq : ∃ᶠ n in atTop, vn n = v₀ := by
    rw [Nat.frequently_atTop_iff_infinite]
    have hinf' := Set.infinite_coe_iff.mp hinf
    refine hinf'.mono ?_
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hn
    exact hn
  obtain ⟨ψ, hψ, hψv⟩ := Filter.extraction_of_frequently_atTop hfreq

  have hball : IsCompact (closedBall (0 : ℂ) (r v₀)) := isCompact_closedBall 0 (r v₀)
  have hmem : ∀ n, zn (ψ n) ∈ closedBall (0 : ℂ) (r v₀) := fun n => by
    have h := hzn (ψ n)
    rw [hψv n] at h
    rw [mem_closedBall, dist_zero_right]
    exact h
  obtain ⟨a, ha, φ₂, hφ₂, hlim⟩ := hball.tendsto_subseq hmem
  have haρ : a ∈ ball (0 : ℂ) (ρ v₀) := by
    rw [mem_closedBall, dist_zero_right] at ha
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ha (hr v₀ hv₀S).2
  have hz : Tendsto (fun n => zn (ψ (φ₂ n))) atTop (𝓝 a) := hlim

  have hw : ∀ n, w ((ψ ∘ φ₂) n) = γ v₀ (zn (ψ (φ₂ n))) := fun n => by
    have h := hγeq (ψ (φ₂ n))
    rw [hψv (φ₂ n)] at h
    exact h.symm
  refine ⟨γ v₀ a, ψ ∘ φ₂, hψ.comp hφ₂, fun f hf => ?_⟩
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨Eventually.of_forall fun n => by rw [Place.ord_zero], ?_⟩
    simp only [evalAt_zero]
    exact tendsto_const_nhds
  · obtain ⟨-, -, han⟩ := hγ v₀ f hf0 a haρ
    have hG : AnalyticAt ℂ (fun u : ℂ => (γ v₀ u).evalAt f) a := han hf
    refine ⟨?_, ?_⟩
    ·
      have h1 : ∀ᶠ u in 𝓝 a, AnalyticAt ℂ (fun u : ℂ => (γ v₀ u).evalAt f) u :=
        hG.eventually_analyticAt
      have h2 : ∀ᶠ u in 𝓝 a, u ∈ ball (0 : ℂ) (ρ v₀) := isOpen_ball.mem_nhds haρ
      have h3 : ∀ᶠ u in 𝓝 a, 0 ≤ (γ v₀ u).ord f := by
        filter_upwards [h1, h2] with u hu1 hu2
        obtain ⟨-, hord, -⟩ := hγ v₀ f hf0 u hu2
        have h4 := hu1.meromorphicOrderAt_nonneg
        rw [hord] at h4
        exact_mod_cast h4
      have h5 := hz.eventually h3
      filter_upwards [h5] with n hn
      rw [hw n]
      exact hn
    ·
      have hc : Tendsto (fun u : ℂ => (γ v₀ u).evalAt f) (𝓝 a) (𝓝 ((γ v₀ a).evalAt f)) :=
        hG.continuousAt
      refine (hc.comp hz).congr fun n => ?_
      rw [Function.comp_apply, hw n]
end
end S_AlgebraicCurve_Place_exists_strictMono_forall_tendsto_evalAt_complex
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion
attribute [-simp] ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom

open AlgebraicCurve
open scoped Topology

theorem AlgebraicCurve.Place.exists_strictMono_forall_tendsto_evalAt_complex
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F] (w : ℕ → Place ℂ F) :
    ∃ (v : Place ℂ F) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ f : F, 0 ≤ v.ord f →
        (∀ᶠ n in Filter.atTop, 0 ≤ (w (φ n)).ord f) ∧
        Filter.Tendsto (fun n => (w (φ n)).evalAt f) Filter.atTop (𝓝 (v.evalAt f)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_exists_strictMono_forall_tendsto_evalAt_complex.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000

open IntermediateField Algebra

theorem solution {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] :
    AlgebraicCurve.IsCurveOver K F ↔ ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  constructor
  · intro h
    exact AlgebraicCurve.IsCurveOver.exists_separating_transcendental
  · rintro ⟨t, htr, hfd, hsep⟩
    exact AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
end S_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open IntermediateField Algebra

namespace AlgebraicCurve

theorem isCurveOver_iff_exists_transcendental_finiteDimensional {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] :
    IsCurveOver K F ↔ ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional.solution
end AlgebraicCurve
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong
attribute [-simp] AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve Filter Topology

namespace CompactValuesComplexCurve

section Places

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem isRational_of_isAlgClosed [IsAlgClosed K] [IsCurveOver K F] (v : Place K F) : v.IsRational := by
  haveI : Module.Finite K v.ResidueField := IsCurveOver.finite_residueField v
  haveI : Algebra.IsIntegral K v.ResidueField := Algebra.IsIntegral.of_finite K v.ResidueField
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := v.ResidueField)).2

theorem evalAt_eq_of_sub_algebraMap_mem_nonunits (v : Place K F) {f : F} (c : K)
    (hf : f ∈ v.toValuationSubring)
    (h : f - algebraMap K F c ∈ v.toValuationSubring.nonunits) : v.evalAt f = c := by
  rw [v.evalAt_of_mem hf]
  have hc : algebraMap K F c ∈ v.toValuationSubring := v.algebraMap_mem' c
  have hsub : (⟨f, hf⟩ : v.toValuationSubring) - ⟨algebraMap K F c, hc⟩ ∈
      IsLocalRing.maximalIdeal v.toValuationSubring := by
    have h' : ((⟨f - algebraMap K F c, sub_mem hf hc⟩ : v.toValuationSubring) : F) ∈
        v.toValuationSubring.nonunits := h
    rw [ValuationSubring.coe_mem_nonunits_iff] at h'
    exact h'
  have hres : IsLocalRing.residue v.toValuationSubring ⟨f, hf⟩ =
      IsLocalRing.residue v.toValuationSubring ⟨algebraMap K F c, hc⟩ := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hsub
  rw [hres]
  exact v.residueInv_algebraMap c

theorem ord_nonneg_of_mem (v : Place K F) {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f := by
  by_cases hf0 : f = 0
  · rw [hf0, Place.ord_zero]
  · have h1 : v.adicValuation f ≤ 1 := by
      have h := (v.adicValuation_coe ⟨f, hf⟩).trans_le (v.heightOneSpectrum.intValuation_le_one ⟨f, hf⟩)
      simpa using h
    have h2 : v.adicValuation f = WithZero.exp (-v.ord f) := by
      unfold Place.ord
      rw [neg_neg, WithZero.exp_log (v.adicValuation_ne_zero hf0)]
    rw [h2, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega

theorem mem_of_ord_nonneg (v : Place K F) {f : F} (h : 0 ≤ v.ord f) : f ∈ v.toValuationSubring := by
  by_cases hf0 : f = 0
  · rw [hf0]; exact zero_mem _
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
    obtain ⟨u, hu⟩ := v.exists_unit_mul_zpow hf0 hπ
    rw [hu, show v.ord f = (((v.ord f).toNat : ℕ) : ℤ) from (Int.toNat_of_nonneg h).symm, zpow_natCast]
    exact mul_mem (u : v.toValuationSubring).2 (pow_mem (π : v.toValuationSubring).2 _)

theorem exists_mem_and_not_mem {v w : Place K F} (hne : v ≠ w) :
    ∃ x : F, x ∈ v.toValuationSubring ∧ x ∉ w.toValuationSubring := by
  by_contra hcon
  push Not at hcon
  have hle : v.toValuationSubring ≤ w.toValuationSubring := fun x hx => hcon x hx
  apply hne
  apply Place.ext
  set P : Ideal v.toValuationSubring := v.toValuationSubring.idealOfLE w.toValuationSubring hle with hP
  have hPw : v.toValuationSubring.ofPrime P = w.toValuationSubring :=
    ValuationSubring.ofPrime_idealOfLE _ _ hle
  by_cases hbot : P = ⊥
  · exfalso
    apply w.ne_top'
    rw [← hPw]
    haveI : (⊥ : Ideal v.toValuationSubring).IsPrime := Ideal.isPrime_bot
    have : v.toValuationSubring.ofPrime P = v.toValuationSubring.ofPrime ⊥ := by
      congr 1
    rw [this]
    exact ValuationSubring.ofPrime_bot _
  · have hmax : P = IsLocalRing.maximalIdeal v.toValuationSubring := by
      haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hbot
      exact IsLocalRing.eq_maximalIdeal inferInstance
    rw [← hPw]
    have : v.toValuationSubring.ofPrime P =
        v.toValuationSubring.ofPrime (IsLocalRing.maximalIdeal v.toValuationSubring) := by
      congr 1
    rw [this, ValuationSubring.ofPrime_top]

end Places

section Values

universe u

variable {K : Type u} [Field K]

def value {Y : Scheme.{u}} (q : Spec (CommRingCat.of K) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : K :=
  by classical exact if h : ⊤ ≤ q ⁻¹ᵁ U then (Scheme.ΓSpecIso (CommRingCat.of K)).hom (q.appLE U ⊤ h s) else 0

theorem value_of_le {Y : Scheme.{u}} (q : Spec (CommRingCat.of K) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U))
    (h : ⊤ ≤ q ⁻¹ᵁ U) :
    value q U s = (Scheme.ΓSpecIso (CommRingCat.of K)).hom (q.appLE U ⊤ h s) := by
  classical
  unfold value
  rw [dif_pos h]

theorem appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

theorem top_le_preimage_iff {Y : Scheme.{u}} (q : Spec (CommRingCat.of K) ⟶ Y) (U : Y.Opens) :
    ⊤ ≤ q ⁻¹ᵁ U ↔ q.base (IsLocalRing.closedPoint K) ∈ U := by
  constructor
  · intro h
    exact h (Set.mem_univ (IsLocalRing.closedPoint K))
  · intro h p _
    have hp : p = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst hp
    exact h

end Values

theorem main (Y : Scheme.{0}) (πY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral Y] [IsProper πY]
    [SmoothOfRelativeDimension 1 πY]
    (σ : ℕ → {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}) :
    ∃ (τ : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ U : Y.Opens, ⊤ ≤ τ.1 ⁻¹ᵁ U →
        (∀ᶠ n in atTop, ⊤ ≤ (σ (φ n)).1 ⁻¹ᵁ U) ∧
        ∀ s : Γ(Y, U), Tendsto (fun n => value (σ (φ n)).1 U s) atTop (𝓝 (value τ.1 U s)) := by
  classical
  letI hAlg : Algebra ℂ Y.functionField := (baseToFunctionField πY).toAlgebra
  obtain ⟨hco, hess, M, e, he, hgerm⟩ :=
    AlgebraicGeometry.SmoothProperCurve.exists_curveModel_iso_germToFunctionField_eq_of_isAlgClosed ℂ Y πY

  obtain ⟨t, ht, hfd, -⟩ :=
    (AlgebraicCurve.isCurveOver_iff_exists_transcendental_finiteDimensional
      (K := ℂ) (F := Y.functionField)).mp hco
  have hfg : ∃ x : Y.functionField, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set Y.functionField)) Y.functionField :=
    ⟨t, ht, hfd⟩

  have hinv : e.inv ≫ M.toBase = πY := by rw [← he, Iso.inv_hom_id_assoc]
  let z : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _} →
      {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _} :=
    fun q => ⟨q.1 ≫ e.inv, by rw [Category.assoc, hinv, q.2]⟩
  have hz1 : ∀ q : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}, (z q).1 ≫ e.hom = q.1 := by
    intro q
    show (q.1 ≫ e.inv) ≫ e.hom = q.1
    simp
  let pl : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _} → Place ℂ Y.functionField :=
    fun q => M.pointEquivPlace (z q)
  have hz_inj : Function.Injective z := by
    intro q q' h
    apply Subtype.ext
    rw [← hz1 q, ← hz1 q', h]
  have hpl_inj : Function.Injective pl := M.pointEquivPlace.injective.comp hz_inj

  obtain ⟨v, φ, hφ, hconv⟩ :=
    AlgebraicCurve.Place.exists_strictMono_forall_tendsto_evalAt_complex Y.functionField hfg (fun n => pl (σ n))

  let τ : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _} :=
    ⟨(M.pointEquivPlace.symm v).1 ≫ e.hom, by rw [Category.assoc, he, (M.pointEquivPlace.symm v).2]⟩
  have hzτ : z τ = M.pointEquivPlace.symm v := by
    apply Subtype.ext
    show ((M.pointEquivPlace.symm v).1 ≫ e.hom) ≫ e.inv = _
    simp
  have hplτ : pl τ = v := by
    show M.pointEquivPlace (z τ) = v
    rw [hzτ, Equiv.apply_symm_apply]
  refine ⟨τ, φ, hφ, fun U hU => ?_⟩
  have hτU : τ.1.base (IsLocalRing.closedPoint ℂ) ∈ U := (top_le_preimage_iff τ.1 U).mp hU
  haveI hUne : Nonempty (Scheme.Opens.toScheme U) := ⟨⟨_, hτU⟩⟩

  have hV : ∀ (q : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}) (hq : ⊤ ≤ q.1 ⁻¹ᵁ U) (s : Γ(Y, U)),
      Y.germToFunctionField U s ∈ (pl q).toValuationSubring ∧
      Y.germToFunctionField U s - algebraMap ℂ Y.functionField (value q.1 U s) ∈
        (pl q).toValuationSubring.nonunits := by
    intro q hq s
    have hqU : ((z q).1 ≫ e.hom).base (IsLocalRing.closedPoint ℂ) ∈ U := by
      rw [hz1 q]; exact (top_le_preimage_iff q.1 U).mp hq
    have hq' : ⊤ ≤ (z q).1 ⁻¹ᵁ (e.hom ⁻¹ᵁ U) := by
      rw [top_le_preimage_iff]
      simpa using hqU
    haveI : Nonempty (Scheme.Opens.toScheme (e.hom ⁻¹ᵁ U)) :=
      ⟨⟨(z q).1.base (IsLocalRing.closedPoint ℂ), (top_le_preimage_iff _ _).mp hq'⟩⟩
    obtain ⟨hmem, hnon⟩ :=
      AlgebraicCurve.CurveModel.functionFieldEquiv_symm_germToFunctionField_mem_and_sub_algebraMap_appLE_mem_nonunits_pointEquivPlace
        M (e.hom ⁻¹ᵁ U) ((e.hom.app U).hom s) (z q) hq'
    rw [hgerm U s] at hmem hnon
    refine ⟨hmem, ?_⟩
    have h4 : q.1.appLE U ⊤ hq = e.hom.app U ≫ (z q).1.appLE (e.hom ⁻¹ᵁ U) ⊤ hq' :=
      (appLE_eq_of_eq (hz1 q) U ⊤ hq').symm.trans (Scheme.Hom.comp_appLE _ _ _ _ _)
    have hval : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((z q).1.appLE (e.hom ⁻¹ᵁ U) ⊤ hq' ((e.hom.app U).hom s)) = value q.1 U s := by
      rw [value_of_le q.1 U s hq, h4]
      rfl
    rw [hval] at hnon
    exact hnon

  have hZ : ((U : Set Y)ᶜ).Finite := AlgebraicCurve.finite_compl_of_isOpen πY U ⟨_, hτU⟩
  let g : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _} → Y := fun q => q.1.base (IsLocalRing.closedPoint ℂ)
  have hg_inj : Function.Injective g := fun q q' h =>
    Subtype.ext (ext_of_apply_closedPoint_eq πY q.2 q'.2 h)
  have hQ : (g ⁻¹' ((U : Set Y)ᶜ)).Finite := hZ.preimage hg_inj.injOn
  have hev : ∀ q' ∈ g ⁻¹' ((U : Set Y)ᶜ), ∀ᶠ n in atTop, σ (φ n) ≠ q' := by
    intro q' hq'
    have hne : v ≠ pl q' := by
      intro h
      apply hq'
      have hq'τ : q' = τ := hpl_inj (by rw [hplτ]; exact h.symm)
      rw [hq'τ]
      exact hτU
    obtain ⟨x, hxv, hxq'⟩ := exists_mem_and_not_mem hne
    have h1 := (hconv x (ord_nonneg_of_mem v hxv)).1
    filter_upwards [h1] with n hn
    intro heq
    apply hxq'
    rw [← heq]
    exact mem_of_ord_nonneg _ hn
  have hall : ∀ᶠ n in atTop, ∀ q' ∈ g ⁻¹' ((U : Set Y)ᶜ), σ (φ n) ≠ q' := hQ.eventually_all.mpr hev
  have hmemU : ∀ᶠ n in atTop, ⊤ ≤ (σ (φ n)).1 ⁻¹ᵁ U := by
    filter_upwards [hall] with n hn
    rw [top_le_preimage_iff]
    by_contra hnot
    exact hn (σ (φ n)) hnot rfl

  refine ⟨hmemU, fun s => ?_⟩
  obtain ⟨hxτ, hxτ'⟩ := hV τ hU s
  rw [hplτ] at hxτ hxτ'
  have hlim := (hconv (Y.germToFunctionField U s) (ord_nonneg_of_mem v hxτ)).2
  have hvval : v.evalAt (Y.germToFunctionField U s) = value τ.1 U s :=
    evalAt_eq_of_sub_algebraMap_mem_nonunits v _ hxτ hxτ'
  rw [hvval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hmemU] with n hn
  obtain ⟨h1, h2⟩ := hV (σ (φ n)) hn s
  exact evalAt_eq_of_sub_algebraMap_mem_nonunits _ _ h1 h2

section General

universe u

variable {K : Type u} [Field K]

theorem value_comp {X Y : Scheme.{u}} (q : Spec (CommRingCat.of K) ⟶ X) (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    value (q ≫ f) U s = value q (f ⁻¹ᵁ U) ((f.app U).hom s) := by
  classical
  by_cases h : ⊤ ≤ (q ≫ f) ⁻¹ᵁ U
  · have h' : ⊤ ≤ q ⁻¹ᵁ (f ⁻¹ᵁ U) := h
    rw [value_of_le _ _ _ h, value_of_le _ _ _ h', Scheme.Hom.comp_appLE]
    rfl
  · have h' : ¬ ⊤ ≤ q ⁻¹ᵁ (f ⁻¹ᵁ U) := h
    unfold value
    rw [dif_neg h, dif_neg h']

end General

theorem isOpen_connectedComponent_of_noetherianSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (x : X) : IsOpen (connectedComponent x) := by
  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)
  have hcompl : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    constructor
    · intro hy
      refine Set.mem_iUnion₂.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
      rw [Set.disjoint_left]
      intro z hzZ hzx
      apply hy
      have hsub : irreducibleComponent y ⊆ connectedComponent x := by
        have h1 := isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent hzZ
        rw [← connectedComponent_eq hzx] at h1
        exact h1
      exact hsub mem_irreducibleComponent
    · intro hy hyx
      obtain ⟨Z, hZ, hyZ⟩ := Set.mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp hZ.2 hyZ hyx
  rw [← isClosed_compl_iff, hcompl]
  exact Set.Finite.isClosed_biUnion (hfin.subset fun Z hZ => hZ.1)
    fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

theorem main_general (Y : Scheme.{0}) (πY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper πY]
    [SmoothOfRelativeDimension 1 πY]
    (σ : ℕ → {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}) :
    ∃ (τ : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _}) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ U : Y.Opens, ⊤ ≤ τ.1 ⁻¹ᵁ U →
        (∀ᶠ n in atTop, ⊤ ≤ (σ (φ n)).1 ⁻¹ᵁ U) ∧
        ∀ s : Γ(Y, U), Tendsto (fun n => value (σ (φ n)).1 U s) atTop (𝓝 (value τ.1 U s)) := by
  classical
  haveI : Smooth πY := SmoothOfRelativeDimension.smooth 1 πY
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian πY
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace πY
  haveI : IsNoetherian Y := {}
  let g : {q : Spec (CommRingCat.of ℂ) ⟶ Y // q ≫ πY = 𝟙 _} → Y := fun q => q.1.base (IsLocalRing.closedPoint ℂ)

  have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := Y)
  haveI := hfin.to_subtype
  have hcomp : ∀ n, ∃ Z ∈ irreducibleComponents Y, g (σ n) ∈ Z := fun n =>
    ⟨_, irreducibleComponent_mem_irreducibleComponents _, mem_irreducibleComponent⟩
  choose Zn hZn hgZn using hcomp
  obtain ⟨⟨Z₀, hZ₀⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun n : ℕ => (⟨Zn n, hZn n⟩ : irreducibleComponents Y))
  have hfreq : ∃ᶠ n in atTop, Zn n = Z₀ := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine (Set.infinite_coe_iff.mp hinf).mono ?_
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hn
    exact hn
  obtain ⟨ψ, hψ, hψZ⟩ := Filter.extraction_of_frequently_atTop hfreq

  set x₀ : Y := g (σ (ψ 0)) with hx₀
  have hCopen : IsOpen (connectedComponent x₀) := isOpen_connectedComponent_of_noetherianSpace x₀
  have hx₀Z : x₀ ∈ Z₀ := by rw [hx₀, ← hψZ 0]; exact hgZn (ψ 0)
  have hZC : Z₀ ⊆ connectedComponent x₀ := by
    have h1 := hZ₀.1.2.isPreconnected.subset_connectedComponent hx₀Z
    exact h1
  have hσC : ∀ n, g (σ (ψ n)) ∈ connectedComponent x₀ := fun n =>
    hZC (by rw [← hψZ n]; exact hgZn (ψ n))
  let U₀ : Y.Opens := ⟨connectedComponent x₀, hCopen⟩
  haveI : Nonempty (Scheme.Opens.toScheme U₀) := ⟨⟨x₀, mem_connectedComponent⟩⟩
  haveI : PreconnectedSpace (Scheme.Opens.toScheme U₀) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  haveI : Smooth (U₀.ι ≫ πY) := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  haveI hint : IsIntegral (Scheme.Opens.toScheme U₀) :=
    AlgebraicGeometry.isIntegral_of_smooth_of_preconnectedSpace (U₀.ι ≫ πY)
  haveI : IsClosedImmersion U₀.ι :=
    IsClosedImmersion.of_isPreimmersion U₀.ι (by rw [Scheme.Opens.range_ι]; exact isClosed_connectedComponent)
  haveI : IsProper (U₀.ι ≫ πY) := inferInstance
  haveI : SmoothOfRelativeDimension 1 (U₀.ι ≫ πY) := by
    have h := AlgebraicGeometry.smoothOfRelativeDimension_comp (n := 0) (m := 1) (f := U₀.ι) πY
    simpa using h

  have hrange : ∀ n, Set.range (σ (ψ n)).1.base ⊆ Set.range U₀.ι.base := by
    intro n
    rintro _ ⟨p, rfl⟩
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hp
    rw [Scheme.Opens.range_ι]
    exact hσC n
  let σ' : ℕ → {q : Spec (CommRingCat.of ℂ) ⟶ Scheme.Opens.toScheme U₀ // q ≫ (U₀.ι ≫ πY) = 𝟙 _} := fun n =>
    ⟨IsOpenImmersion.lift U₀.ι (σ (ψ n)).1 (hrange n), by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact (σ (ψ n)).2⟩
  have hσ' : ∀ n, (σ' n).1 ≫ U₀.ι = (σ (ψ n)).1 := fun n => IsOpenImmersion.lift_fac _ _ _
  obtain ⟨τ', φ, hφ, hmain⟩ := main (Scheme.Opens.toScheme U₀) (U₀.ι ≫ πY) σ'
  refine ⟨⟨τ'.1 ≫ U₀.ι, by rw [Category.assoc]; exact τ'.2⟩, ψ ∘ φ, hψ.comp hφ, fun U hU => ?_⟩
  have hU' : ⊤ ≤ τ'.1 ⁻¹ᵁ (U₀.ι ⁻¹ᵁ U) := hU
  obtain ⟨hmem, hval⟩ := hmain (U₀.ι ⁻¹ᵁ U) hU'
  refine ⟨?_, fun s => ?_⟩
  · filter_upwards [hmem] with n hn
    show ⊤ ≤ (σ (ψ (φ n))).1 ⁻¹ᵁ U
    rw [← hσ' (φ n)]
    exact hn
  · show Tendsto (fun n => value (σ (ψ (φ n))).1 U s) atTop (𝓝 (value (τ'.1 ≫ U₀.ι) U s))
    rw [value_comp]
    refine (hval ((U₀.ι.app U).hom s)).congr fun n => ?_
    show value (σ' (φ n)).1 (U₀.ι ⁻¹ᵁ U) ((U₀.ι.app U).hom s) = value (σ (ψ (φ n))).1 U s
    rw [← hσ' (φ n), value_comp]

end CompactValuesComplexCurve

open CategoryTheory AlgebraicGeometry NeronModelInfra Filter Topology in
theorem solution
    (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper g] (hsm : SmoothOfRelativeDimension 1 g)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) :
    ∃ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P (φ n)).1 ⁻¹ᵁ U,
          ∀ f : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P (φ n)).1.appLE U ⊤ (hP n h)) f) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) f))) := by
  classical
  haveI := hsm
  obtain ⟨τ, φ, hφ, hmain⟩ := CompactValuesComplexCurve.main_general Y g P
  refine ⟨τ, φ, hφ, fun U _ hQ => ?_⟩
  obtain ⟨hmem, hval⟩ := hmain U hQ
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hmem
  refine ⟨n₀, hn₀, fun f => ?_⟩
  have h1 := hval f
  rw [CompactValuesComplexCurve.value_of_le τ.1 U f hQ] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  rw [dif_pos hn, CompactValuesComplexCurve.value_of_le _ U f (hn₀ n hn)]
end
end S_AlgebraicGeometry_exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
attribute [-simp] AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra Filter Topology

theorem AlgebraicGeometry.exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex
    (Y : Scheme.{0}) (g : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper g] (hsm : SmoothOfRelativeDimension 1 g)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) :
    ∃ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P (φ n)).1 ⁻¹ᵁ U,
          ∀ f : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P (φ n)).1.appLE U ⊤ (hP n h)) f) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) f))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_tendsto_appLE_mapPt_complex

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

theorem solution
    {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
    (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (hP : ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s)))) :
    ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ (mapPt φ hφ Q).1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (mapPt φ hφ (P n)).1 ⁻¹ᵁ U,
          ∀ s : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((mapPt φ hφ (P n)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((mapPt φ hφ Q).1.appLE U ⊤ hx) s))) := by
  intro V hV hQV
  let p₀ : ↥(Spec (CommRingCat.of ℂ)) := default
  have hmem : Q.1.base p₀ ∈ (φ ⁻¹ᵁ V : X.Opens) := by
    have := hQV (show p₀ ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)
    exact this
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hmem (φ ⁻¹ᵁ V).2
  have hUV' : (U : X.Opens) ≤ φ ⁻¹ᵁ V := hUV
  have hQU : ⊤ ≤ Q.1 ⁻¹ᵁ (U : X.Opens) := by
    intro p _
    rw [Subsingleton.elim p p₀]
    exact hxU
  obtain ⟨n₀, hPU, hconv⟩ := hP U hU hQU
  have hPV : ∀ n, n₀ ≤ n → ⊤ ≤ (mapPt φ hφ (P n)).1 ⁻¹ᵁ V := by
    intro n hn p hp
    show ((P n).1 ≫ φ).base p ∈ V
    exact hUV' (hPU n hn hp)
  refine ⟨n₀, hPV, fun t => ?_⟩
  have key : ∀ (n : ℕ) (h : n₀ ≤ n), ((mapPt φ hφ (P n)).1.appLE V ⊤ (hPV n h)) t =
      ((P n).1.appLE (U : X.Opens) ⊤ (hPU n h)) (φ.appLE V U hUV' t) := by
    intro n h
    show _ = (φ.appLE V U hUV' ≫ (P n).1.appLE (U : X.Opens) ⊤ (hPU n h)) t
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl
  have keyQ : ((mapPt φ hφ Q).1.appLE V ⊤ hQV) t = (Q.1.appLE (U : X.Opens) ⊤ hQU) (φ.appLE V U hUV' t) := by
    show _ = (φ.appLE V U hUV' ≫ Q.1.appLE (U : X.Opens) ⊤ hQU) t
    rw [Scheme.Hom.appLE_comp_appLE]
    rfl
  have hfun : (fun n : ℕ => if h : n₀ ≤ n then
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((mapPt φ hφ (P n)).1.appLE V ⊤ (hPV n h)) t) else 0) =
      (fun n : ℕ => if h : n₀ ≤ n then
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE (U : X.Opens) ⊤ (hPU n h)) (φ.appLE V U hUV' t)) else 0) := by
    funext n
    by_cases h : n₀ ≤ n
    · rw [dif_pos h, dif_pos h, key n h]
    · rw [dif_neg h, dif_neg h]
  rw [hfun, keyQ]
  exact hconv _
end S_AlgebraicGeometry_tendsto_appLE_mapPt_complex
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

theorem AlgebraicGeometry.tendsto_appLE_mapPt_complex
    {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
    (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (hP : ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s)))) :
    ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ (mapPt φ hφ Q).1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (mapPt φ hφ (P n)).1 ⁻¹ᵁ U,
          ∀ s : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((mapPt φ hφ (P n)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((mapPt φ hφ Q).1.appLE U ⊤ hx) s))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_tendsto_appLE_mapPt_complex.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_tendsto_appLE_of_tendsto_appLE_of_isAffineOpen_complex

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

namespace SectionValueConvergenceLocal

variable {Z : Scheme.{0}}

def val (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s : Γ(Z, U)) : ℂ := by
  classical
  exact if h : ⊤ ≤ p ⁻¹ᵁ U then (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.appLE U ⊤ h s) else 0

theorem val_of_le (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s : Γ(Z, U)) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    val p U s = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.appLE U ⊤ h s) := by
  classical
  unfold val; rw [dif_pos h]

theorem val_mul (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s t : Γ(Z, U)) :
    val p U (s * t) = val p U s * val p U t := by
  classical
  unfold val; split_ifs <;> simp

theorem val_pow (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s : Γ(Z, U)) (m : ℕ) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    val p U (s ^ m) = val p U s ^ m := by
  rw [val_of_le _ _ _ h, val_of_le _ _ _ h, map_pow, map_pow]

theorem val_res (p : Spec (CommRingCat.of ℂ) ⟶ Z) {V W : Z.Opens} (i : V ≤ W) (t : Γ(Z, W))
    (h : ⊤ ≤ p ⁻¹ᵁ V) :
    val p V (Z.presheaf.map (homOfLE i).op t) = val p W t := by
  have hW : ⊤ ≤ p ⁻¹ᵁ W := h.trans (Scheme.Hom.preimage_mono _ i)
  rw [val_of_le _ _ _ h, val_of_le _ _ _ hW,
    ← CommRingCat.comp_apply (Z.presheaf.map (homOfLE i).op) (p.appLE V ⊤ h) t, Scheme.Hom.map_appLE]

theorem top_le_iff (p : Spec (CommRingCat.of ℂ) ⟶ Z) (O : Z.Opens) :
    ⊤ ≤ p ⁻¹ᵁ O ↔ p.base (IsLocalRing.closedPoint ℂ) ∈ O := by
  constructor
  · intro h; exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h x _
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hx; exact h

theorem top_le_opens_iff (O : (Spec (CommRingCat.of ℂ)).Opens) :
    ⊤ ≤ O ↔ IsLocalRing.closedPoint ℂ ∈ O := by
  constructor
  · intro hh; exact hh (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro hh x _
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hx; exact hh

theorem top_le_preimage_basicOpen_iff (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens)
    (h : ⊤ ≤ p ⁻¹ᵁ U) (r : Γ(Z, U)) :
    ⊤ ≤ p ⁻¹ᵁ Z.basicOpen r ↔ val p U r ≠ 0 := by
  rw [val_of_le _ _ _ h]
  have h1 : (Spec (CommRingCat.of ℂ)).basicOpen (p.appLE U ⊤ h r) = ⊤ ⊓ p ⁻¹ᵁ Z.basicOpen r :=
    Scheme.basicOpen_appLE p ⊤ U h r
  rw [top_inf_eq] at h1
  rw [← h1, top_le_opens_iff, AlgebraicGeometry.basicOpen_eq_of_affine']
  change (IsLocalRing.closedPoint ℂ ∈ PrimeSpectrum.basicOpen _) ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  change _ ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem tendsto_iff_val {p : ℕ → (Spec (CommRingCat.of ℂ) ⟶ Z)} {q : Spec (CommRingCat.of ℂ) ⟶ Z}
    (U : Z.Opens) (n₀ : ℕ) (hp : ∀ n, n₀ ≤ n → ⊤ ≤ (p n) ⁻¹ᵁ U) (hq : ⊤ ≤ q ⁻¹ᵁ U) (s : Γ(Z, U)) :
    Tendsto (fun n : ℕ => if h : n₀ ≤ n then
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((p n).appLE U ⊤ (hp n h)) s) else 0)
      atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((q.appLE U ⊤ hq) s))) ↔
    Tendsto (fun n => val (p n) U s) atTop (𝓝 (val q U s)) := by
  rw [val_of_le _ _ _ hq]
  refine Filter.tendsto_congr' (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
  beta_reduce
  rw [dif_pos hn, val_of_le]

end SectionValueConvergenceLocal

open SectionValueConvergenceLocal in
theorem solution
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)}
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (U₀ : X.Opens) (hU₀ : IsAffineOpen U₀) (hQ₀ : ⊤ ≤ Q.1 ⁻¹ᵁ U₀) (n₀ : ℕ) (hP₀ : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U₀)
    (h₀ : ∀ s : Γ(X, U₀),
      Tendsto (fun n : ℕ => if h : n₀ ≤ n then
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U₀ ⊤ (hP₀ n h)) s) else 0)
        atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U₀ ⊤ hQ₀) s)))) :
    ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s))) := by
  classical
  intro U hU hx
  let x₀ : X := Q.1.base (IsLocalRing.closedPoint ℂ)
  have hx₀U : x₀ ∈ U := (top_le_iff _ _).1 hx
  have hx₀U₀ : x₀ ∈ U₀ := (top_le_iff _ _).1 hQ₀
  obtain ⟨r, hrU, hx₀r⟩ := hU₀.exists_basicOpen_le ⟨x₀, hx₀U⟩ hx₀U₀

  have hv₀ : ∀ s : Γ(X, U₀), Tendsto (fun n => val (P n).1 U₀ s) atTop (𝓝 (val Q.1 U₀ s)) :=
    fun s => (tendsto_iff_val U₀ n₀ hP₀ hQ₀ s).1 (h₀ s)
  have hQD : ⊤ ≤ Q.1 ⁻¹ᵁ X.basicOpen r := (top_le_iff _ _).2 hx₀r
  have hrQ : val Q.1 U₀ r ≠ 0 := (top_le_preimage_basicOpen_iff Q.1 U₀ hQ₀ r).1 hQD

  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hv₀ r).eventually_ne hrQ).and (eventually_ge_atTop n₀))
  have hPD : ∀ n, N ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ X.basicOpen r := fun n hn =>
    (top_le_preimage_basicOpen_iff (P n).1 U₀ (hP₀ n (hN n hn).2) r).2 (hN n hn).1
  have hPU : ∀ n, N ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U := fun n hn =>
    (hPD n hn).trans (Scheme.Hom.preimage_mono _ hrU)
  refine ⟨N, hPU, fun s => ?_⟩
  rw [tendsto_iff_val U N hPU hx s]

  haveI := hU₀.isLocalization_basicOpen r
  let s' : Γ(X, X.basicOpen r) := X.presheaf.map (homOfLE hrU).op s
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hsa⟩ := IsLocalization.surj (Submonoid.powers r) s'
  obtain ⟨m, rfl⟩ := hb

  have key : ∀ (q : Spec (CommRingCat.of ℂ) ⟶ X), ⊤ ≤ q ⁻¹ᵁ X.basicOpen r → ⊤ ≤ q ⁻¹ᵁ U₀ →
      val q U s = val q U₀ a / val q U₀ r ^ m := by
    intro q hqD hqU₀
    have hr0 : val q U₀ r ≠ 0 := (top_le_preimage_basicOpen_iff q U₀ hqU₀ r).1 hqD
    have h1 : val q (X.basicOpen r) s' * val q (X.basicOpen r) (algebraMap Γ(X, U₀) Γ(X, X.basicOpen r) (r ^ m)) =
        val q (X.basicOpen r) (algebraMap Γ(X, U₀) Γ(X, X.basicOpen r) a) := by
      rw [← val_mul, hsa]
    have halg : ∀ b : Γ(X, U₀), algebraMap Γ(X, U₀) Γ(X, X.basicOpen r) b =
        X.presheaf.map (homOfLE (X.basicOpen_le r)).op b := fun b => rfl
    rw [halg, halg, val_res q (X.basicOpen_le r) _ hqD, val_res q (X.basicOpen_le r) _ hqD,
      val_pow _ _ _ _ hqU₀] at h1
    have h2 : val q (X.basicOpen r) s' = val q U s := val_res q hrU s hqD
    rw [h2] at h1
    rw [eq_div_iff (pow_ne_zero m hr0), h1]
  rw [key Q.1 hQD hQ₀]
  have lim := (hv₀ a).div ((hv₀ r).pow m) (pow_ne_zero m hrQ)
  refine lim.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  rw [Pi.div_apply]
  exact (key (P n).1 (hPD n hn) (hP₀ n (hN n hn).2)).symm
end
end S_AlgebraicGeometry_tendsto_appLE_of_tendsto_appLE_of_isAffineOpen_complex
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

theorem AlgebraicGeometry.tendsto_appLE_of_tendsto_appLE_of_isAffineOpen_complex
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)}
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (U₀ : X.Opens) (hU₀ : IsAffineOpen U₀) (hQ₀ : ⊤ ≤ Q.1 ⁻¹ᵁ U₀) (n₀ : ℕ) (hP₀ : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U₀)
    (h₀ : ∀ s : Γ(X, U₀),
      Tendsto (fun n : ℕ => if h : n₀ ≤ n then
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U₀ ⊤ (hP₀ n h)) s) else 0)
        atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U₀ ⊤ hQ₀) s)))) :
    ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_tendsto_appLE_of_tendsto_appLE_of_isAffineOpen_complex.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_tendsto_appLE_pullbackLift_complex

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology TensorProduct

namespace SectionValueConvergenceProduct

variable {Z : Scheme.{0}}

def val (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s : Γ(Z, U)) : ℂ := by
  classical
  exact if h : ⊤ ≤ p ⁻¹ᵁ U then (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.appLE U ⊤ h s) else 0

theorem val_of_le (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s : Γ(Z, U)) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    val p U s = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.appLE U ⊤ h s) := by
  classical
  unfold val; rw [dif_pos h]

theorem val_zero (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) : val p U 0 = 0 := by
  classical
  unfold val; split_ifs <;> simp

theorem val_add (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s t : Γ(Z, U)) :
    val p U (s + t) = val p U s + val p U t := by
  classical
  unfold val; split_ifs <;> simp

theorem val_mul (p : Spec (CommRingCat.of ℂ) ⟶ Z) (U : Z.Opens) (s t : Γ(Z, U)) :
    val p U (s * t) = val p U s * val p U t := by
  classical
  unfold val; split_ifs <;> simp

theorem appLE_eq_of_eq {X Y : Scheme.{0}} {a b : X ⟶ Y} (h : a = b) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ a ⁻¹ᵁ U) : a.appLE U V e = b.appLE U V (h ▸ e) := by
  subst h; rfl

theorem val_appLE_of_comp_eq {X Y : Scheme.{0}} (φ : X ⟶ Y) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) (hq : p ≫ φ = q)
    (U : Y.Opens) (W : X.Opens) (hW : W ≤ φ ⁻¹ᵁ U) (hp : ⊤ ≤ p ⁻¹ᵁ W) (s : Γ(Y, U)) :
    val p W (φ.appLE U W hW s) = val q U s := by
  have hqU : ⊤ ≤ q ⁻¹ᵁ U := by
    rw [← hq, Scheme.Hom.comp_preimage]
    exact hp.trans (Scheme.Hom.preimage_mono _ hW)
  rw [val_of_le _ _ _ hp, val_of_le _ _ _ hqU,
    ← CommRingCat.comp_apply (φ.appLE U W hW) (p.appLE W ⊤ hp) s, Scheme.Hom.appLE_comp_appLE,
    appLE_eq_of_eq hq]

theorem tendsto_iff_val {p : ℕ → (Spec (CommRingCat.of ℂ) ⟶ Z)} {q : Spec (CommRingCat.of ℂ) ⟶ Z}
    (U : Z.Opens) (n₀ : ℕ) (hp : ∀ n, n₀ ≤ n → ⊤ ≤ (p n) ⁻¹ᵁ U) (hq : ⊤ ≤ q ⁻¹ᵁ U) (s : Γ(Z, U)) :
    Tendsto (fun n : ℕ => if h : n₀ ≤ n then
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((p n).appLE U ⊤ (hp n h)) s) else 0)
      atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((q.appLE U ⊤ hq) s))) ↔
    Tendsto (fun n => val (p n) U s) atTop (𝓝 (val q U s)) := by
  rw [val_of_le _ _ _ hq]
  refine Filter.tendsto_congr' (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
  beta_reduce
  rw [dif_pos hn, val_of_le]

end SectionValueConvergenceProduct

open SectionValueConvergenceProduct in
theorem solution
    {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (hP : ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s))))
    (P' : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) (Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g)
    (hP' : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q'.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P' n).1 ⁻¹ᵁ U,
          ∀ s : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P' n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q'.1.appLE U ⊤ hx) s)))) :
    ∀ (U : (pullback f g).Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ (⟨pullback.lift Q.1 Q'.1 (Q.2.trans Q'.2.symm), by rw [pullback.lift_fst_assoc]; exact Q.2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (⟨pullback.lift (P n).1 (P' n).1 ((P n).2.trans (P' n).2.symm), by rw [pullback.lift_fst_assoc]; exact (P n).2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1 ⁻¹ᵁ U,
          ∀ s : Γ((pullback f g), U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((⟨pullback.lift (P n).1 (P' n).1 ((P n).2.trans (P' n).2.symm), by rw [pullback.lift_fst_assoc]; exact (P n).2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((⟨pullback.lift Q.1 Q'.1 (Q.2.trans Q'.2.symm), by rw [pullback.lift_fst_assoc]; exact Q.2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1.appLE U ⊤ hx) s))) := by
  classical

  let pr : ℕ → (Spec (CommRingCat.of ℂ) ⟶ pullback f g) := fun n =>
    pullback.lift (P n).1 (P' n).1 ((P n).2.trans (P' n).2.symm)
  let q : Spec (CommRingCat.of ℂ) ⟶ pullback f g := pullback.lift Q.1 Q'.1 (Q.2.trans Q'.2.symm)
  have hpr_fst : ∀ n, pr n ≫ pullback.fst f g = (P n).1 := fun n => pullback.lift_fst _ _ _
  have hpr_snd : ∀ n, pr n ≫ pullback.snd f g = (P' n).1 := fun n => pullback.lift_snd _ _ _
  have hq_fst : q ≫ pullback.fst f g = Q.1 := pullback.lift_fst _ _ _
  have hq_snd : q ≫ pullback.snd f g = Q'.1 := pullback.lift_snd _ _ _

  have hQpt : Q.1.base (IsLocalRing.closedPoint ℂ) ∈ (⊤ : X.Opens) := trivial
  obtain ⟨U, hU, hQU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) hQpt
  have hQ'pt : Q'.1.base (IsLocalRing.closedPoint ℂ) ∈ (⊤ : Y.Opens) := trivial
  obtain ⟨V, hV, hQ'V, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Y.isBasis_affineOpens) hQ'pt
  have top_le_iff : ∀ {T : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ T) (O : T.Opens),
      ⊤ ≤ p ⁻¹ᵁ O ↔ p.base (IsLocalRing.closedPoint ℂ) ∈ O := by
    intro T p O
    constructor
    · intro h; exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
    · intro h x _
      have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst hx; exact h
  have hQU' : ⊤ ≤ Q.1 ⁻¹ᵁ U := (top_le_iff _ _).2 hQU
  have hQ'V' : ⊤ ≤ Q'.1 ⁻¹ᵁ V := (top_le_iff _ _).2 hQ'V
  obtain ⟨n₁, hP₁, hs₁⟩ := hP U hU hQU'
  obtain ⟨n₂, hP₂, hs₂⟩ := hP' V hV hQ'V'

  let W₀ : (pullback f g).Opens := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V
  letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
  letI := Scheme.TwoAffineOpenCover.algebraOfHom g V
  letI := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst f g ≫ f)
    (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)
  obtain ⟨hW₀, e, he⟩ :=
    AlgebraicGeometry.Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      f g U hU V hV

  have mem_W₀ : ∀ (p : Spec (CommRingCat.of ℂ) ⟶ pullback f g),
      ⊤ ≤ (p ≫ pullback.fst f g) ⁻¹ᵁ U → ⊤ ≤ (p ≫ pullback.snd f g) ⁻¹ᵁ V → ⊤ ≤ p ⁻¹ᵁ W₀ := by
    intro p h1 h2
    rw [Scheme.Hom.comp_preimage] at h1 h2
    show ⊤ ≤ p ⁻¹ᵁ (pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf h1 h2
  have hqW₀ : ⊤ ≤ q ⁻¹ᵁ W₀ := mem_W₀ q (by rw [hq_fst]; exact hQU') (by rw [hq_snd]; exact hQ'V')
  let n₀ := max n₁ n₂
  have hprW₀ : ∀ n, n₀ ≤ n → ⊤ ≤ (pr n) ⁻¹ᵁ W₀ := fun n hn =>
    mem_W₀ (pr n) (by rw [hpr_fst]; exact hP₁ n ((le_max_left _ _).trans hn))
      (by rw [hpr_snd]; exact hP₂ n ((le_max_right _ _).trans hn))

  have hv₁ : ∀ a : Γ(X, U), Tendsto (fun n => val (P n).1 U a) atTop (𝓝 (val Q.1 U a)) :=
    fun a => (tendsto_iff_val U n₁ hP₁ hQU' a).1 (hs₁ a)
  have hv₂ : ∀ b : Γ(Y, V), Tendsto (fun n => val (P' n).1 V b) atTop (𝓝 (val Q'.1 V b)) :=
    fun b => (tendsto_iff_val V n₂ hP₂ hQ'V' b).1 (hs₂ b)

  have hten : ∀ t : Γ(X, U) ⊗[ℂ] Γ(Y, V),
      Tendsto (fun n => val (pr n) W₀ (e t)) atTop (𝓝 (val q W₀ (e t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, val_zero]; exact tendsto_const_nhds
    | tmul a b =>
      rw [he a b, val_mul,
        val_appLE_of_comp_eq _ q Q.1 hq_fst U W₀ inf_le_left hqW₀,
        val_appLE_of_comp_eq _ q Q'.1 hq_snd V W₀ inf_le_right hqW₀]
      refine ((hv₁ a).mul (hv₂ b)).congr' (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
      beta_reduce
      rw [val_mul,
        val_appLE_of_comp_eq _ (pr n) (P n).1 (hpr_fst n) U W₀ inf_le_left (hprW₀ n hn),
        val_appLE_of_comp_eq _ (pr n) (P' n).1 (hpr_snd n) V W₀ inf_le_right (hprW₀ n hn)]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, val_add]; exact h₁.add h₂
  have hval₀ : ∀ s : Γ(pullback f g, W₀),
      Tendsto (fun n => val (pr n) W₀ s) atTop (𝓝 (val q W₀ s)) := by
    intro s
    obtain ⟨t, rfl⟩ := e.surjective s
    exact hten t

  have h₀ : ∀ s : Γ(pullback f g, W₀),
      Tendsto (fun n : ℕ => if h : n₀ ≤ n then
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((pr n).appLE W₀ ⊤ (hprW₀ n h)) s) else 0)
        atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((q.appLE W₀ ⊤ hqW₀) s))) :=
    fun s => (tendsto_iff_val W₀ n₀ hprW₀ hqW₀ s).2 (hval₀ s)
  exact AlgebraicGeometry.tendsto_appLE_of_tendsto_appLE_of_isAffineOpen_complex
    (f := pullback.fst f g ≫ f)
    (fun n => ⟨pr n, by rw [pullback.lift_fst_assoc]; exact (P n).2⟩)
    ⟨q, by rw [pullback.lift_fst_assoc]; exact Q.2⟩ W₀ hW₀ hqW₀ n₀ hprW₀ h₀
end
end S_AlgebraicGeometry_tendsto_appLE_pullbackLift_complex
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

theorem AlgebraicGeometry.tendsto_appLE_pullbackLift_complex
    {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)
    (hP : ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s))))
    (P' : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g) (Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) g)
    (hP' : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q'.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P' n).1 ⁻¹ᵁ U,
          ∀ s : Γ(Y, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P' n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q'.1.appLE U ⊤ hx) s)))) :
    ∀ (U : (pullback f g).Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ (⟨pullback.lift Q.1 Q'.1 (Q.2.trans Q'.2.symm), by rw [pullback.lift_fst_assoc]; exact Q.2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (⟨pullback.lift (P n).1 (P' n).1 ((P n).2.trans (P' n).2.symm), by rw [pullback.lift_fst_assoc]; exact (P n).2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1 ⁻¹ᵁ U,
          ∀ s : Γ((pullback f g), U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((⟨pullback.lift (P n).1 (P' n).1 ((P n).2.trans (P' n).2.symm), by rw [pullback.lift_fst_assoc]; exact (P n).2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((⟨pullback.lift Q.1 Q'.1 (Q.2.trans Q'.2.symm), by rw [pullback.lift_fst_assoc]; exact Q.2⟩ : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (pullback.fst f g ≫ f)).1.appLE U ⊤ hx) s))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_tendsto_appLE_pullbackLift_complex.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_tendsto_appLE_complex
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt
attribute [-instance] AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk
attribute [-simp] ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology

namespace AbelianVarietyComplexConvergence

abbrev Pt {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) := SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f

def Conv {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} (P : ℕ → Pt f) (Q : Pt f) : Prop :=
  ∀ (U : X.Opens), IsAffineOpen U → ∀ (hx : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P n).1 ⁻¹ᵁ U,
          ∀ s : Γ(X, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P n).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hx) s)))

theorem conv_const {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} (Q : Pt f) : Conv (fun _ => Q) Q := by
  intro U hU hQ
  refine ⟨0, fun n _ => hQ, fun s => ?_⟩
  have : (fun n : ℕ => if h : 0 ≤ n then (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) s) else 0) =
      fun _ => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) s) := funext fun n => dif_pos (Nat.zero_le n)
  rw [this]
  exact tendsto_const_nhds

theorem conv_subseq {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)} {P : ℕ → Pt f} {Q : Pt f} (h : Conv P Q)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Conv (fun n => P (ψ n)) Q := by
  intro U hU hQ
  obtain ⟨n₀, hP, hc⟩ := h U hU hQ
  refine ⟨n₀, fun n hn => hP (ψ n) (le_trans hn (hψ.id_le n)), fun s => ?_⟩
  refine ((hc s).comp hψ.tendsto_atTop).congr' ?_
  rw [EventuallyEq, eventually_atTop]
  refine ⟨n₀, fun n hn => ?_⟩
  simp only [Function.comp_apply]
  rw [dif_pos (le_trans hn (hψ.id_le n)), dif_pos hn]

section Mul

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)

noncomputable def pairPt (x y : Pt f) : Pt (pullback.fst f f ≫ f) :=
  ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm), by rw [pullback.lift_fst_assoc]; exact x.2⟩

noncomputable def pfst : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.fst f f, rfl⟩
noncomputable def secondProjectionOver : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.snd f f, pullback.condition.symm⟩

noncomputable def μ : pullback f f ⟶ G := (L.mul _ (pfst (f := f)) (secondProjectionOver (f := f))).1

theorem μ_over : μ L ≫ f = pullback.fst f f ≫ f := (L.mul _ (pfst (f := f)) (secondProjectionOver (f := f))).2

theorem mul_eq_mapPt (x y : Pt f) : L.mul (𝟙 _) x y = mapPt (μ L) (μ_over L) (pairPt x y) := by
  have h := L.mul_natural (pullback.fst f f ≫ f) (𝟙 _) (pairPt x y).1 (pairPt x y).2 (pfst (f := f)) (secondProjectionOver (f := f))
  have hx : schemeHomOverComp (pairPt x y).1 (pairPt x y).2 (pfst (f := f)) = x :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hy : schemeHomOverComp (pairPt x y).1 (pairPt x y).2 (secondProjectionOver (f := f)) = y :=
    Subtype.ext (pullback.lift_snd _ _ _)
  rw [hx, hy] at h
  rw [← h]
  rfl

theorem conv_mul {P P' : ℕ → Pt f} {Q Q' : Pt f} (hP : Conv P Q) (hP' : Conv P' Q') :
    Conv (fun n => L.mul (𝟙 _) (P n) (P' n)) (L.mul (𝟙 _) Q Q') := by
  have e : (fun n => L.mul (𝟙 _) (P n) (P' n)) = fun n => mapPt (μ L) (μ_over L) (pairPt (P n) (P' n)) :=
    funext fun n => mul_eq_mapPt L _ _
  rw [e, mul_eq_mapPt]
  exact AlgebraicGeometry.tendsto_appLE_mapPt_complex (μ L) (μ_over L) (fun n => pairPt (P n) (P' n)) (pairPt Q Q')
    (AlgebraicGeometry.tendsto_appLE_pullbackLift_complex P Q hP P' Q' hP')

theorem conv_foldr {ι : Type} (l : List ι) (Ps : ι → ℕ → Pt f) (Qs : ι → Pt f) (h : ∀ i ∈ l, Conv (Ps i) (Qs i)) :
    Conv (fun k => (l.map (fun i => Ps i k)).foldr (fun Q R => L.mul (𝟙 _) Q R) (L.one (𝟙 _)))
      ((l.map Qs).foldr (fun Q R => L.mul (𝟙 _) Q R) (L.one (𝟙 _))) := by
  induction l with
  | nil => simpa using conv_const (L.one _)
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact conv_mul L (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

end Mul

theorem diag {n : ℕ} {C : Fin n → Scheme.{0}} {c : ∀ i : Fin n, C i ⟶ Spec (CommRingCat.of ℂ)}
    [∀ i, IsProper (c i)] (hsm : ∀ i, SmoothOfRelativeDimension 1 (c i))
    (y : ℕ → ∀ i : Fin n, Pt (c i)) :
    ∀ s : Finset (Fin n), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∃ z : Pt (c i), Conv (fun k => y (φ k) i) z := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s hi ih =>
    obtain ⟨φ, hφ, hs⟩ := ih
    obtain ⟨z, ψ, hψ, hconv⟩ := AlgebraicGeometry.exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex
      (C i) (c i) (hsm i) (fun k => y (φ k) i)
    refine ⟨fun k => φ (ψ k), hφ.comp hψ, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact ⟨z, hconv⟩
    · obtain ⟨z', hz'⟩ := hs j hj'
      exact ⟨z', conv_subseq hz' hψ⟩

end AbelianVarietyComplexConvergence

open AbelianVarietyComplexConvergence in
theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    ∃ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (U : G.Opens), IsAffineOpen U → ∀ (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P (φ n)).1 ⁻¹ᵁ U,
          ∀ s : Γ(G, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P (φ n)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) s))) := by
  classical
  obtain ⟨n, C, c, ν, hν, hC, hgen⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_smoothProperCurves_sum_surjective_of_isAlgClosed ℂ f L hA g hdim
  choose y hy using fun k => hgen (P k)
  haveI : ∀ i, IsProper (c i) := fun i => (hC i).1
  obtain ⟨φ, hφ, hz⟩ := diag (fun i => (hC i).2.1) y Finset.univ
  choose z hzconv using fun i => hz i (Finset.mem_univ i)
  refine ⟨(List.ofFn (fun i : Fin n => mapPt (ν i) (hν i) (z i))).foldr
      (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of ℂ))) Q R) (L.one (𝟙 (Spec (CommRingCat.of ℂ)))), φ, hφ, ?_⟩
  have hconv := conv_foldr L (List.finRange n) (fun i k => mapPt (ν i) (hν i) (y (φ k) i)) (fun i => mapPt (ν i) (hν i) (z i))
    (fun i _ => AlgebraicGeometry.tendsto_appLE_mapPt_complex (ν i) (hν i) _ _ (hzconv i))
  have e1 : (fun k => P (φ k)) = fun k => ((List.finRange n).map (fun i => mapPt (ν i) (hν i) (y (φ k) i))).foldr
      (fun Q R => L.mul (𝟙 (Spec (CommRingCat.of ℂ))) Q R) (L.one (𝟙 (Spec (CommRingCat.of ℂ)))) := by
    funext k; rw [← List.ofFn_eq_map]; exact (hy (φ k)).symm
  show Conv (fun k => P (φ k)) _
  rw [e1, List.ofFn_eq_map]
  exact hconv
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_tendsto_appLE_complex
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx
attribute [-instance] AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt
attribute [-instance] AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj
attribute [-simp] AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq
attribute [-simp] AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk
attribute [-simp] ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

open CategoryTheory NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Filter Topology open AlgebraicGeometry hiding exists_tendsto_appLE_of_isProper_of_smoothOfRelativeDimension_one_complex

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_tendsto_appLE_complex
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} (L : RelativeGroupLaw ℂ f)
    (hA : AbelianSchemePropertyBundle ℂ f) {g : ℕ}
    (hdim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (P : ℕ → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :
    ∃ (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ (U : G.Opens), IsAffineOpen U → ∀ (hQ : ⊤ ≤ Q.1 ⁻¹ᵁ U),
        ∃ n₀ : ℕ, ∃ hP : ∀ n, n₀ ≤ n → ⊤ ≤ (P (φ n)).1 ⁻¹ᵁ U,
          ∀ s : Γ(G, U),
            Tendsto (fun n : ℕ => if h : n₀ ≤ n then
                (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((P (φ n)).1.appLE U ⊤ (hP n h)) s) else 0)
              atTop (𝓝 ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((Q.1.appLE U ⊤ hQ) s))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_tendsto_appLE_complex.solution
end
