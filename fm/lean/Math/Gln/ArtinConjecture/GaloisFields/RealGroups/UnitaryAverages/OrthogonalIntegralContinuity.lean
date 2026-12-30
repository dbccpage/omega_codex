import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.RealGroups.WhittakerInjectivity.ShearIntegrability
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
open ArtinGaloisProofs.DerivativeWordDecay (orthogonalToComplexMatrix continuous_oc isUnit_det_orthogonal_complexify)
open ArtinGaloisProofs.UnitaryAverageTestFunction (u_det)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

abbrev UnitaryMatrixGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ
abbrev StrictUpperRealCoordinates (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2} → ℝ

instance mFC : FirstCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (FirstCountableTopology (Fin N → Fin N → ℂ))
instance mSC : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
instance uFC : FirstCountableTopology (UnitaryMatrixGroup N) :=
  TopologicalSpace.firstCountableTopology_induced _ _ (Subtype.val : UnitaryMatrixGroup N → Matrix (Fin N) (Fin N) ℂ)
instance uSC : SecondCountableTopology (UnitaryMatrixGroup N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

def OrthogonalOrbitIntegral (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (k : UnitaryMatrixGroup N) (b : StrictUpperRealCoordinates N) : ℂ :=
  ∫ o, v (orthogonalToComplexMatrix o * (ArtinGalois.EllipticWhittakerLocal.uB b * (k : Matrix (Fin N) (Fin N) ℂ))) ∂μ

theorem continuous_orthogonalOrbitIntegral (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsFiniteMeasure μ]
    {v : Matrix (Fin N) (Fin N) ℂ → ℂ} (hv : ContinuousOn v {g | IsUnit g.det}) :
    Continuous (fun p : UnitaryMatrixGroup N × StrictUpperRealCoordinates N => OrthogonalOrbitIntegral μ v p.1 p.2) := by
  have hc : Continuous (Function.uncurry fun (p : UnitaryMatrixGroup N × StrictUpperRealCoordinates N) (o : Matrix.orthogonalGroup (Fin N) ℝ) =>
      v (orthogonalToComplexMatrix o * (ArtinGalois.EllipticWhittakerLocal.uB p.2 * (p.1 : Matrix (Fin N) (Fin N) ℂ)))) := by
    refine hv.comp_continuous ?_ fun q => ?_
    · exact (continuous_oc.comp continuous_snd).matrix_mul
        ((ArtinGaloisProofs.a5_l2i.continuous_unipotent₂.comp (continuous_snd.comp continuous_fst)).matrix_mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
    · rw [Set.mem_ofPred_eq, det_mul, det_mul]
      exact (isUnit_det_orthogonal_complexify _).mul ((ArtinGaloisProofs.a5_l2i.isUnit_det_unipotent _).mul (u_det _))
  simpa [OrthogonalOrbitIntegral] using continuous_parametric_integral_of_continuous hc isCompact_univ (μ := μ)

theorem phi_eq {μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)} {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) (k : UnitaryMatrixGroup N) (b : StrictUpperRealCoordinates N) :
    Φ ((k : Matrix (Fin N) (Fin N) ℂ)⁻¹ * ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) *
      (k : Matrix (Fin N) (Fin N) ℂ).map conj) = OrthogonalOrbitIntegral μ v k b := by
  have hg : IsUnit (ArtinGalois.EllipticWhittakerLocal.uB b * (k : Matrix (Fin N) (Fin N) ℂ)).det := by
    rw [det_mul]; exact (ArtinGaloisProofs.a5_l2i.isUnit_det_unipotent b).mul (u_det k)
  have h := hΦ _ hg
  rw [Matrix.mul_inv_rev, Matrix.map_mul] at h
  show _ = ∫ o, v (orthogonalToComplexMatrix o * (ArtinGalois.EllipticWhittakerLocal.uB b * (k : Matrix (Fin N) (Fin N) ℂ))) ∂μ
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

theorem phi_one {μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)} {v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ) (b : StrictUpperRealCoordinates N) :
    Φ ((ArtinGalois.EllipticWhittakerLocal.uB b)⁻¹ * (ArtinGalois.EllipticWhittakerLocal.uB b).map conj) = OrthogonalOrbitIntegral μ v 1 b := by
  have h := hΦ _ (ArtinGaloisProofs.a5_l2i.isUnit_det_unipotent b)
  show _ = ∫ o, v (orthogonalToComplexMatrix o * (ArtinGalois.EllipticWhittakerLocal.uB b * ((1 : UnitaryMatrixGroup N) : Matrix (Fin N) (Fin N) ℂ))) ∂μ
  simp only [OneMemClass.coe_one, Matrix.mul_one]
  exact h

theorem decay0 {κ : ℕ} {Φ : Matrix (Fin N) (Fin N) ℂ → ℂ} (h : ArtinGalois.EllipticWhittakerLocal.Decay κ Φ) :
    ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 → ‖Φ s‖ ≤ C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
  obtain ⟨C, hC⟩ := h 0
  refine ⟨C, fun s hs => ?_⟩
  have := hC s hs
  rw [norm_iteratedFDeriv_zero] at this
  have e : (1 + (0 : Matrix (Fin N) (Fin N) ℂ)).map conj = 1 := by
    rw [add_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)
  simpa [e] using this

theorem mnorm_le_of_entries {A : Matrix (Fin N) (Fin N) ℂ} (h : ∀ i j, ‖A i j‖ ≤ 1) :
    ArtinGalois.KA.entrywiseNorm A ≤ (N : ℝ) * N := by
  unfold ArtinGalois.KA.entrywiseNorm
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (N : ℝ) * N := by simp

theorem inv_map_entry (k : UnitaryMatrixGroup N) (i j : Fin N) :
    ‖((k : Matrix (Fin N) (Fin N) ℂ)⁻¹.map conj) i j‖ ≤ 1 := by
  have hinv : (k : Matrix (Fin N) (Fin N) ℂ)⁻¹ = star (k : Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 k.2)
  rw [hinv]
  simpa [Matrix.star_apply] using entry_norm_bound_of_unitary k.2 j i

end ArtinGaloisProofs.UnitaryAverageStoneWeierstrass
