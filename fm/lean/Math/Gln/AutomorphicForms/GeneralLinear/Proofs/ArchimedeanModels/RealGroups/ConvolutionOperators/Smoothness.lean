import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.GardingVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator BoundedContinuousFunction ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.GardingVectorConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.NearIdentityTestVectors

theorem main : SmoothVectors₃.AllRightTranslationProperties → BumpProductAsSingleIntegral → SmoothVectorSmoothAtEachPlace → BumpProductMapsToSmoothVectors := by
  intro _ hI hsm k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hCS β hβ v hv
  obtain ⟨ms, bs, ν, α, hν, a1, a2, a3, hE⟩ := hI k 𝕜 μ ι A f.n β hμ hβ
  have hcs : v ∈ SmoothVectorOrbitMap.ContinuousVectors (pE k f.n) := (hCS.2 v hv).2.2.1
  obtain ⟨hint, hS⟩ := @garding_integrable_and_smooth _ _ _ _ ms bs _ _ _ _ _ ν hν v hcs α a1 a2 a3
  set w : AdelicBoundedContinuous k f.n := ∫ m, α m • SmoothVectorOrbitMap.orb (pE k f.n) v m ∂ν with hwd
  have hw : w ∈ 𝒰 := SmoothVectorOrbitMap.int_mem 𝒰 hCS.1 fun m => 𝒰.smul_of_tower_mem _ (by
    unfold SmoothVectorOrbitMap.orb; split_ifs; exacts [(hCS.2 v hv).2.2.2 _, 𝒰.zero_mem])
  have he : (w : G k f.n → ℂ) = archKernelOperatorProd μ A β v := by
    funext g
    rw [hE]
    have := (BoundedContinuousFunction.evalCLM ℂ g).integral_comp_comm hint
    rw [← hwd] at this
    refine Eq.trans this.symm (integral_congr_ae (ae_of_all _ fun m => ?_))
    show (α m • SmoothVectorOrbitMap.orb (pE k f.n) v m) g = _
    rw [BoundedContinuousFunction.smul_apply, Complex.real_smul]
    rfl
  exact ⟨w, hw, he, smooth_iff_orbit_smooth.2 hS, hsm k 𝕜 ι A f.n w (smooth_iff_orbit_smooth.2 hS)⟩

end GeneralLinearForms.Proofs₂.GardingVectorConvolution
