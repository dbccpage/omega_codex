import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.CasimirBasis
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.ExponentialsGenerate
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.LieAlgebraAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.CasimirLaplacianEnv
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.FiniteVectorTypes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothConvolutionFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.InvariantKernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.RapidDecay
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.GoodKernels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.ApproximateIdentities
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.ConvolutionLaplacian
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.SmoothVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.FiniteDimension
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.CuspFormsBounded
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Density
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Splitting
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.ModuleClosure
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Admissibility
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Modules
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

open GeneralLinearForms.Spectrum in
theorem base (hn : 0 < n) (hη : IsUnitary η) : ∃ (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H), Base η μ U J := by
  obtain ⟨μ, hμ, -⟩ := (MultOne.multiplicityOne k n hn).1
  have h2 := quotientProbabilityMeasure_of_isInvariant hn hμ (isClosed_rational_central_subgroup hn)
  have h3 := constantTerms_of_isInvariant_isUnitary hn hμ hη h2
  have h4 := cuspSpaceDictionary_of_constantTerms hn hμ hη h2 h3
  have h5 := cuspidalCompleteness_of_constantTerms hn hμ hη h2 h3
  have h7 := cuspidalSmoothing_of_complete hn hμ hη h2 h3 h5
  have h9 := cuspidal_spectrum_orthogonality hn hμ hη h2
  obtain ⟨H, _, _, _, _, U, J, hs⟩ := cuspidal_hilbert_space hn hμ hη h2 h3 h4 h5
  have h10 := cusp_form_generated_space hn hμ hη h2 h3 h4 h9 hs
  exact ⟨μ, H, _, _, ‹_›, U, J, hn, hμ, hη, h2, h3, h4, h5, h7, h10, hs,
    cuspidal_spectrum_decomposition hn hμ hη h2 h3 h4 h7 (double_smoothing_cusp_form hn hμ hη h2 h3 h7) h9 hilbert_sum_multiplicity_one hs h10⟩

theorem borelJacquet : End := fun k _ _ n η hn hη => by
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨μ, H, _, _, _, U, J, b⟩ := base hn hη
  obtain ⟨r, e, he⟩ : ExistsCasimirFamily k n := casimirBasis_holds hn
  have h2 : St_gen k n := exponentials_generate hn
  have h3 : St_lie k n := borelJacquet_lie_algebra_action hn h2
  have h4 : St_env e := lf_env hn he h2 h3
  have h5 : St_fin e := borelJacquet_finite_vector_types hn he h2 h3 h4
  have h6 : St_par k n := smooth_convolution_families hn
  have h7 : InvariantSmoothingKernelsSmallSupport k n := invariantSmoothingKernelsSmallSupport_of hn h6
  have h8 : ConvolutionGrowthAndRapidDecay k n := rapidDecay_holds hn
  have h9 : St_good n η := borelJacquet_good_kernels b h3 h7 h8
  have h10 : ApproximateIdentityExists n η := approximateIdentityExists_of_goodKernels hn h7 h9
  have h11 : ConvolutionCommutesLaplacian η e := convolutionCommutesLaplacian_of_casimir hn he h2 h3 h4
  have h12 : SmoothVectorSpaceProperties η U J := smoothVectors_of_base b h2 h3
  have h13 : St_rel η e := borelJacquet_finite_dimension b he h2 h3 h4 h10 h12
  have h14 : St_hc η e := borelJacquet_hc b he h2 h3 h4 h5 h10 h11 h12 h13
  have h15 : St_den η U J := borelJacquet_density b he h2 h3 h4 h10 h11 h12 h13 h14
  have h16 : St_spl η J := borelJacquet_splitting b he h2 h3 h4 h12 h13 h14
  have h17 : St_core η U J := borelJacquet_module_closure b he h2 h3 h4 h12 h13 h14 h15 h16
  have h18 : St_adm η e := borelJacquet_admissibility b he h2 h3 h4 h5 h10 h12 h13 h14 h15
  have h19 : ∃ S : Reps n η → Submodule ℂ (G k n → ℂ), Matches η S := exists_submodules_matches b he h2 h3 h5 h12 h13 h14 h15 h16 h17 h18
  refine ⟨fun φ h z => ?_, h19⟩
  obtain ⟨M, p, -, v⟩ := (h14.1 φ).1 h
  exact ((h12.2 φ v.1).2.2.1 z).1
end GeneralLinearForms.BorelJacquet
