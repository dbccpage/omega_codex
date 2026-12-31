import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Convolution
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AnnihilatingKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GeneralLinearGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Scaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.LinearChangeOfVariables
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open scoped Matrix.Norms.Operator

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem hg : ArchimedeanWhittakerIntegrals.St_hg := GeneralLinearHaarMeasure₂.main (ArchimedeanCharacterProperties.main RealOrComplexCharacters.main) (HaarLinearChangeOfVariables.main HaarMeasureScaling₂.main)

theorem oe : Topology.IsOpenEmbedding (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) := Units.isOpenEmbedding_val

instance sc : SecondCountableTopology (GL (Fin n) 𝕜) :=
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  oe.isEmbedding.secondCountableTopology
instance lc : LocallyCompactSpace (GL (Fin n) 𝕜) :=
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
  oe.locallyCompactSpace

def IsContinuousCompactSupport₁₁ (F : GL (Fin n) 𝕜 → ℂ) : Prop := Continuous F ∧ HasCompactSupport F

theorem cc_of (κ : Mx n 𝕜 → ℂ) (h : Cpt κ) : IsContinuousCompactSupport₁₁ fun x : GL (Fin n) 𝕜 => κ x.val := by
  have hc : Continuous fun x : GL (Fin n) 𝕜 => (x.val : Mx n 𝕜) := Units.continuous_val
  refine ⟨h.1.comp hc, ?_⟩
  refine HasCompactSupport.intro (K := (Units.val : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜) ⁻¹' (tsupport κ))
    (oe.isInducing.isCompact_preimage' h.2.1 fun x hx => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := h.2.2 hx
    exact ⟨u, hu⟩
  · exact image_eq_zero_of_notMem_tsupport hx

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (η : Measure (GL (Fin n) 𝕜)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
  (hIG : ∀ F : GL (Fin n) 𝕜 → ℂ, (IGc μ F ↔ Integrable F η) ∧ GeneralLinearIntegral μ F = ∫ x, F x ∂η)

include hIG in
theorem admissibleKernel_of_compactlySupported (F : GL (Fin n) 𝕜 → ℂ) (h : IsContinuousCompactSupport₁₁ F) : IsRapidlyIntegrableKernel μ F := by
  refine ⟨h.1, fun r => ?_⟩
  rw [(hIG _).1]
  exact (h.1.mul (continuous_ofReal.comp (WhittakerCutoffContinuation.groupNorm_continuous.pow r))).integrable_of_hasCompactSupport h.2.mul_right

include hIG in
theorem rightConvolution_integral_eq_kernelConvolution (ρ : Measure (GL (Fin n) 𝕜)) [IsFiniteMeasure ρ] (S : Set (GL (Fin n) 𝕜)) (hSc : IsCompact S) (hS : ∀ᵐ o ∂ρ, o ∈ S)
    (e : GL (Fin n) 𝕜 → ℂ) (he : Continuous e) (K : GL (Fin n) 𝕜 → ℂ) (hK : IsContinuousCompactSupport₁₁ K) : IsContinuousCompactSupport₁₁ (cv ρ e K) ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g,
      Integrable (fun x => K x * ∫ o, e o * h (g * j x * j o) ∂ρ) η ∧
      Rb μ j K (fun g' => ∫ o, e o * h (g' * j o) ∂ρ) g = Rb μ j (cv ρ e K) h g := by
  refine ⟨⟨continuous_kernelConvolution ρ S hSc hS e he K hK.1 hK.2, hasCompactSupport_kernelConvolution ρ S hSc hS e K hK.2⟩, fun H _ j h hh g => ?_⟩
  have e1 : ∀ x o, h (g * j x * j o) = (fun y => h (g * j y)) (x * o) := fun x o => by simp [map_mul, mul_assoc]
  simp only [e1]
  refine ⟨integrable_kernel_mul_integral_translate η ρ S hSc hS e he K hK.1 hK.2 _ (hh g), ?_⟩
  unfold Rb
  rw [(hIG _).2, (hIG _).2]
  simp only [e1]
  exact integral_kernel_mul_integral_eq_kernelConvolution η ρ S hSc hS e he K hK.1 hK.2 _ (hh g)

include hIG in
theorem rightConvolution_compactAverage (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (ε : GL (Fin n) 𝕜 → ℂ) (he : Continuous ε) (K : GL (Fin n) 𝕜 → ℂ) (hK : IsContinuousCompactSupport₁₁ K) : IsContinuousCompactSupport₁₁ (cv ν ε K) ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g,
      Integrable (fun x => K x * eK ν j ε h (g * j x)) η ∧ Rb μ j K (eK ν j ε h) g = Rb μ j (cv ν ε K) h g := by
  have := hν.1
  exact rightConvolution_integral_eq_kernelConvolution μ η hIG ν {x | IsUnitaryGL x} SmoothIwasawaBounds.cpt hν.2.1 ε he K hK

include hIG in
theorem rightConvolution_rightConvolution (K₂ : GL (Fin n) 𝕜 → ℂ) (h₂ : IsContinuousCompactSupport₁₁ K₂) (K : GL (Fin n) 𝕜 → ℂ) (hK : IsContinuousCompactSupport₁₁ K) : IsContinuousCompactSupport₁₁ (cv (η.restrict (tsupport K₂)) K₂ K) ∧
    ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (h : H → ℂ), (∀ g, Continuous fun x => h (g * j x)) → ∀ g,
      Integrable (fun x => K x * Rb μ j K₂ h (g * j x)) η ∧ Rb μ j K (Rb μ j K₂ h) g = Rb μ j (cv (η.restrict (tsupport K₂)) K₂ K) h g := by
  have hfin : IsFiniteMeasure (η.restrict (tsupport K₂)) := ⟨by rw [Measure.restrict_apply_univ]; exact h₂.2.isCompact.measure_lt_top⟩
  have hG := rightConvolution_integral_eq_kernelConvolution μ η hIG (η.restrict (tsupport K₂)) (tsupport K₂) h₂.2.isCompact (ae_restrict_mem h₂.2.isCompact.measurableSet) K₂ h₂.1 K hK
  refine ⟨hG.1, fun H _ j h hh g => ?_⟩
  have e1 : Rb μ j K₂ h = fun g' => ∫ o, K₂ o * h (g' * j o) ∂(η.restrict (tsupport K₂)) := by
    funext g'
    unfold Rb
    rw [(hIG _).2]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [e1]
  exact hG.2 H j h hh g

end GeneralLinearForms.Proofs₂.AdmissibilityKernelPolynomials
