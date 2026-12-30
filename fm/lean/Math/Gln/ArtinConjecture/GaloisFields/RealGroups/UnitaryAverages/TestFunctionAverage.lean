import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.RightDerivativeWords
import Mathlib.Analysis.CStarAlgebra.Matrix
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitaryAverageTestFunction
open ArtinGaloisProofs.DerivativeWordDecay (orthogonalToComplexMatrix continuous_oc isUnit_det_orthogonal_complexify orthogonalGroup_compactSpace borelSpace_realOrthogonalGroup)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

instance uBorel (N : ℕ) : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩

instance u_compact : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have : ((Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ))) = {A | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [this]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      entry_norm_bound_of_unitary hA i j

theorem u_det (k : Matrix.unitaryGroup (Fin N) ℂ) : IsUnit (k : Matrix (Fin N) (Fin N) ℂ).det :=
  Matrix.isUnit_det_of_right_inverse (Matrix.mem_unitaryGroup_iff.1 k.2)

theorem integral_swap_orthogonal_unitary (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ]
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [IsFiniteMeasure ν]
    (F : Matrix.orthogonalGroup (Fin N) ℝ → Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (hF : Continuous (Function.uncurry F)) :
    ∫ o, ∫ k, F o k ∂ν ∂μ = ∫ k, ∫ o, F o k ∂μ ∂ν :=
  integral_integral_swap_of_hasCompactSupport hF (HasCompactSupport.of_compactSpace _)

theorem avg_phi (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ]
    (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) [IsFiniteMeasure ν]
    {α : Matrix.unitaryGroup (Fin N) ℂ → ℂ} (hα : Continuous α)
    {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (hv : ContinuousOn v {g | IsUnit g.det}) (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) :
    ArtinGalois.EllipticWhittakerLocal.PhiOf μ (ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage ν α v) (ArtinGalois.EllipticWhittakerLocal.PhiAvg ν α Φ) := by
  intro g hg
  show ∫ k, Φ ((k : Matrix (Fin N) (Fin N) ℂ)⁻¹ * (g⁻¹ * g.map conj) * (k : Matrix (Fin N) (Fin N) ℂ).map conj) * α k ∂ν =
    ∫ o, ∫ k, v (orthogonalToComplexMatrix o * g * (k : Matrix (Fin N) (Fin N) ℂ)) * α k ∂ν ∂μ
  have hc : Continuous (Function.uncurry fun (o : Matrix.orthogonalGroup (Fin N) ℝ)
      (k : Matrix.unitaryGroup (Fin N) ℂ) => v (orthogonalToComplexMatrix o * g * (k : Matrix (Fin N) (Fin N) ℂ)) * α k) := by
    refine Continuous.mul (hv.comp_continuous ?_ fun p => ?_) (hα.comp continuous_snd)
    · exact ((continuous_oc.comp continuous_fst).matrix_mul continuous_const).matrix_mul
        (continuous_subtype_val.comp continuous_snd)
    · rw [Set.mem_ofPred_eq, det_mul, det_mul]
      exact ((isUnit_det_orthogonal_complexify p.1).mul hg).mul (u_det p.2)
  rw [integral_swap_orthogonal_unitary μ ν _ hc]
  refine integral_congr_ae (.of_forall fun k => ?_)
  have hgk : IsUnit (g * (k : Matrix (Fin N) (Fin N) ℂ)).det := by
    rw [det_mul]; exact hg.mul (u_det k)
  have h := hΦ _ hgk
  rw [Matrix.mul_inv_rev, Matrix.map_mul] at h
  show Φ _ * α k = ∫ o, v (orthogonalToComplexMatrix o * g * (k : Matrix (Fin N) (Fin N) ℂ)) * α k ∂μ
  rw [integral_mul_const]
  simp only [orthogonalToComplexMatrix, Matrix.mul_assoc] at h ⊢
  rw [h]

end ArtinGaloisProofs.UnitaryAverageTestFunction

theorem ArtinGalois.EllipticWhittakerLocal.unitaryAveragePeriodFubiniClaim_holds : ArtinGalois.EllipticWhittakerLocal.UnitaryAveragePeriodFubiniClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.UnitaryAveragePeriodFubiniClaim ArtinGalois.EllipticWhittakerLocal.UnitaryAveragePeriodFubini
  intro N μ ν α v Φ _ hμ hν hα hv hΦ
  exact ArtinGaloisProofs.UnitaryAverageTestFunction.avg_phi μ ν hα hv hΦ
