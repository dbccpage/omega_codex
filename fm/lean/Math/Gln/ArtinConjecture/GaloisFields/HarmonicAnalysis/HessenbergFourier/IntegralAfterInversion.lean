import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.HessenbergFourier.UnipotentCoordinates
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z ArtinGalois.AutZ
open scoped Classical
noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
namespace ArtinGaloisProofs.HessenbergFourierIdentity
variable {x : LocalCorrespondence.LF} {n : ℕ}

def UnipotentTraceFourierIntegral (D : LocalCorrespondence.Ms x) (Φ : (Fin n → Fin n → x.K) → ℂ) (w : UnipotentIndex n → x.K) : ℂ :=
  ∫ m, Φ m * (D.ψ (trace (unip w * Matrix.of m)) : ℂ) ∂muM D n

theorem rmul_eq (g : x.G n) (m : Fin n → Fin n → x.K) : Matrix.of (rmul g m) = Matrix.of m * g.val := by
  ext i j; simp [rmul, Matrix.mul_apply, vecMul, dotProduct]

theorem step1 (D : LocalCorrespondence.Ms x) (φ : Fn x n) (g : x.G n) (v : UnipotentIndex n → x.K) :
    godementJacquetFourier D φ (g⁻¹ * (unipotentGL₂ (n := n) v)⁻¹).val =
      ((‖g.val.det‖ ^ n : ℝ) : ℂ) * UnipotentTraceFourierIntegral D (fun m => φ (rmul g m)) (unipotentInverseCoords v) := by
  unfold godementJacquetFourier UnipotentTraceFourierIntegral
  rw [integral_rmul D g]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  change φ (rmul g m) * (D.ψ (trace (Matrix.of (g⁻¹ * (unipotentGL₂ (n := n) v)⁻¹).val * Matrix.of (rmul g m))) : ℂ) = _
  congr 3
  rw [rmul_eq, Units.val_mul, Matrix.coe_units_inv (unipotentGL₂ v), val_unipotentGL, ← unip_unipotentInverseCoords]
  change trace (g⁻¹.val * unip (unipotentInverseCoords v) * (Matrix.of m * g.val)) = _
  rw [show g⁻¹.val * unip (unipotentInverseCoords v) * (Matrix.of m * g.val) = g⁻¹.val * (unip (unipotentInverseCoords v) * Matrix.of m) * g.val by
    simp only [Matrix.mul_assoc]]
  exact Matrix.trace_units_conj' g _

theorem step2 (D : LocalCorrespondence.Ms x) (Φ : (Fin n → Fin n → x.K) → ℂ) :
    ∫ v, UnipotentTraceFourierIntegral D Φ (unipotentInverseCoords v) * (D.ψ (superdiagonalSum₇ v) : ℂ) ∂Measure.pi (fun _ => D.dx) =
      ∫ z, UnipotentTraceFourierIntegral D Φ (-(fun s => z ((eN n).symm s))) *
        (D.ψ ((fun k => if (eN n k).1.1.val + 1 = (eN n k).1.2.val then (1 : x.K) else 0) ⬝ᵥ z) : ℂ)
        ∂ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu D (Fin (rN n)) := by
  have := D.haar
  have e1 : ∀ v : UnipotentIndex n → x.K, UnipotentTraceFourierIntegral D Φ (unipotentInverseCoords v) * (D.ψ (superdiagonalSum₇ v) : ℂ) =
      (fun w => UnipotentTraceFourierIntegral D Φ w * (D.ψ (-superdiagonalSum₇ w) : ℂ)) (unipotentInverseCoords v) := fun v => by
    simp only [sdv_ivc_eq_neg, neg_neg]
  simp_rw [e1]
  rw [integral_unipotentInverseCoords D (fun w => UnipotentTraceFourierIntegral D Φ w * (D.ψ (-superdiagonalSum₇ w) : ℂ))]
  simp only [superdiagonalSum_neg, neg_neg]
  have hp := measurePreserving_piCongrLeft (α := fun _ : UnipotentIndex n => x.K) (fun _ => D.dx) (eN n)
  rw [← hp.integral_comp' (fun w => UnipotentTraceFourierIntegral D Φ (-w) * (D.ψ (superdiagonalSum₇ w) : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hz : (MeasurableEquiv.piCongrLeft (fun _ : UnipotentIndex n => x.K) (eN n)) z = fun s => z ((eN n).symm s) := by
    funext s
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  simp only [hz, sdv_comp_eN_symm_eq_dotProduct]

end ArtinGaloisProofs.HessenbergFourierIdentity
