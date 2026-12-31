import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ConvolutionInduction

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : JacquetFunctionals.St_k1 → JacquetFunctionals.InducedSpaceStability → SmoothVectorsStableUnderDerivatives → SmoothVectorTranslationBound → GroupIntegralInversionInvariant → St_int → PrincipalSeriesPairingBound → CoefficientJointContinuity → BorelFunctionalSmoothCoefficients := by
  intro hk1 hk1d htA _ higv hint hpkb htcn k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hcs h𝒱 hprt
  have hp := hpkb k 𝕜 μ ι A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hcs h𝒱 hprt
  have C : Cx μ ν A 𝒱 τ (fun i => mir (x i)) :=
    { haar := hμ
      nu := hν
      tr := fun v hv y => (htA k 𝕜 μ ι A f M 𝒰 𝒱 hcs h𝒱 v hv).1 y
      tc := htcn k 𝕜 μ ι A f M 𝒰 𝒱 τ hcs h𝒱 hprt.ct
      cn := fun i φ hφ => (hk1 𝕜 f.n φ φ hφ.1 hφ.1).1
      rt := fun i φ hφ g => (hk1d 𝕜 f.n _ φ φ hφ hφ).2.2.2.2 g
      inv := hp.2
      bd := hp.1
      int := fun τ' hct i F hF v hv => by
        obtain ⟨u, hu, e, _, e2⟩ := hint k 𝕜 μ ι A f M 𝒰 𝒱 τ' hμ hcs h𝒱 hct i F hF v hv
        exact ⟨u, hu, e, e2⟩
      integral_inv₂ := fun F => (higv 𝕜 μ f.n F hμ).1
      km := fun F h => kernelCondition_conj_inv μ higv hμ h }
  constructor
  · intro v hv h hh
    exact C.itg hv hh
  intro φ hφ ρ F hF v hv u hu eu
  have hcv : ∀ i, Continuous fun g => GeneralLinearIntegral μ fun x => F i x * φ i (g * x) := fun i => continuous_groupIntegral_translate μ (hF i).1 (C.cn i _ (hφ i))
  constructor
  · have h0 := C.itg hv (h := fun i g => GeneralLinearIntegral μ fun x => F i x * φ i (g * x)) hcv
    beta_reduce at h0
    exact h0
  obtain ⟨u2, hu2, e, e3⟩ := C.ind (fun i => (hF i).1) _ (Finset.nodup_toList Finset.univ) φ hφ v hv
  have h2 : u2 = u := by
    unfold complexKernelOperatorProd at eu
    exact DFunLike.coe_injective (e.trans eu.symm)
  have h3 : ph μ F φ (Finset.univ : Finset ι).toList = fun i g => GeneralLinearIntegral μ fun x => F i x * φ i (g * x) := by
    funext i; simp [ph]
  rw [← h3, e3, h2]

end GeneralLinearForms.Proofs₂.InducedPairingConvolution
