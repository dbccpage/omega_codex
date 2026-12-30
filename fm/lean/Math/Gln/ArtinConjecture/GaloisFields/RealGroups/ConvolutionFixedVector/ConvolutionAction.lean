import Gln.ArtinConjecture.GaloisFields.RealGroups.ConvolutionFixedVector.ConvolutionCentral
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.TestFunctionConvolution₂
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem mul_R {h₁ h₂ v : ComplexMatrixType N → ℂ} (ht₁ : ArtinGalois.EllipticWhittakerLocal.TestGL h₁) (ht₂ : ArtinGalois.EllipticWhittakerLocal.TestGL h₂)
    (hv : ContinuousOn v {g | IsUnit g.det}) (g : ComplexMatrixType N) (hg : IsUnit g.det) :
    ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h₁ (ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h₂ v) g = ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction (ArtinGalois.EllipticWhittakerLocal.matrixConvolution h₁ h₂) v g := by
  have := isAddHaarMeasure_volume_entries N
  set F : ComplexCoordinateVector N × ComplexCoordinateVector N → ℂ := fun q => Ker h₁ h₂ (Matrix.of q.2, q.1) * v (g * Matrix.of q.2) with hF
  set S3 : Set (ComplexCoordinateVector N) := (fun M : ComplexMatrixType N => (fun i j => M i j : ComplexCoordinateVector N)) '' PP h₁ h₂ with hS3
  have hS3c : IsCompact S3 := (isCompact_PP ht₁.2.1 ht₂.2.1).image
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i))
  have hS : IsCompact (SupportCoordinateSet h₁ ×ˢ S3) := (isCompact_SX ht₁.2.1).prod hS3c
  have hof : Continuous fun q : ComplexCoordinateVector N × ComplexCoordinateVector N => Matrix.of q.2 := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have hFc : ContinuousOn F (SupportCoordinateSet h₁ ×ˢ S3) := by
    refine ((contDiff_convolutionKernel ht₁ ht₂).continuous.comp (hof.prodMk continuous_fst)).continuousOn.mul ?_
    refine hv.comp (continuous_const.matrix_mul hof).continuousOn fun q hq => ?_
    obtain ⟨M, hM, e⟩ := hq.2
    show IsUnit (g * Matrix.of q.2).det
    rw [Matrix.det_mul]
    refine hg.mul ?_
    rw [← e]
    exact PP_subset_isUnit_det ht₁ ht₂ hM
  have hFi : Integrable F ((volume : Measure (ComplexCoordinateVector N)).prod volume) := by
    have e : (SupportCoordinateSet h₁ ×ˢ S3).indicator F = F := by
      refine Set.indicator_eq_self.2 fun q hq => ?_
      obtain ⟨a, b⟩ := Ker_zero ht₁ (Matrix.of q.2, q.1) (left_ne_zero_of_mul hq)
      exact ⟨b, ⟨_, a, rfl⟩⟩
    rw [← e]
    have : SFinite (volume : Measure (ComplexCoordinateVector N)) := inferInstance
    exact (hFc.integrableOn_compact hS).integrable_indicator hS.isClosed.measurableSet
  have hin : ∀ x : ComplexCoordinateVector N, h₁ (Matrix.of x) * ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h₂ v (g * Matrix.of x) = ∫ z, F (x, z) := by
    intro x
    by_cases hx : h₁ (Matrix.of x) = 0
    · simp [hF, Ker, hx]
    · have hu : IsUnit (Matrix.of x).det := ht₁.2.2 (subset_tsupport _ hx)
      have hc := cov_left (Matrix.of x) hu fun M => h₂ ((Matrix.of x)⁻¹ * M) * v (g * M)
      simp only [Matrix.nonsing_inv_mul_cancel_left _ _ hu, ← Matrix.mul_assoc g] at hc
      unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
      rw [hc, ← mul_assoc, ← integral_const_mul]
      congr 1; ext z
      simp only [hF, Ker]
      ring
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction at hin ⊢
  rw [integral_congr_ae (ae_of_all _ hin), integral_integral_swap (f := fun x z => F (x, z)) hFi]
  congr 1; ext z
  rw [conv_eq, ← integral_mul_const]

end ArtinGaloisProofs.TestFunctionConvolution₂

theorem ArtinGalois.EllipticWhittakerLocal.testFunctionConvolutionClaim_holds : ArtinGalois.EllipticWhittakerLocal.TestFunctionConvolutionClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.TestFunctionConvolutionClaim ArtinGalois.EllipticWhittakerLocal.TestFunctionConvolution
  intro N h₁ h₂ ht₁ ht₂
  exact ⟨ArtinGaloisProofs.TestFunctionConvolution₂.conv_test ht₁ ht₂, ArtinGaloisProofs.TestFunctionConvolution₂.isUnitaryConjInvariant_convolution,
    fun v hv g hg => ArtinGaloisProofs.TestFunctionConvolution₂.mul_R ht₁ ht₂ hv g hg⟩
