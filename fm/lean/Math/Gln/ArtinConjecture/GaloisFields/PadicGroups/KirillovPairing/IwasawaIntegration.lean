import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.IwasawaIntegralRightInvariant

theorem eval_mul_integralGL {x : LocalCorrespondence.LF} {m : ℕ} {f : x.G m → ℂ} (hf : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant f)
    (M : Matrix (Fin m) (Fin m) x.K) (hM : M.det ≠ 0) (k : RamanujanSelberg.KO x.v m) :
    LocalCorrespondence.ev f (M * k.1.val) = LocalCorrespondence.ev f M := by
  obtain ⟨u, hu⟩ := k.2
  have h1 : ∀ i j, ‖k.1.val i j‖ ≤ 1 := fun i j => by
    rw [← hu]; exact Valued.toNormedField.norm_le_one_iff.2 (u.val i j).2
  have h2 : ∀ i j, ‖(k.1⁻¹).val i j‖ ≤ 1 := fun i j => by
    rw [← hu, ← map_inv]; exact Valued.toNormedField.norm_le_one_iff.2 ((u⁻¹).val i j).2
  have hk : (M * k.1.val).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero hM ((isUnit_iff_isUnit_det _).1 k.1.isUnit).ne_zero
  simp only [LocalCorrespondence.ev]
  rw [dif_pos hk, dif_pos hM, ← hf (GeneralLinearGroup.mkOfDetNeZero M hM) k.1 h1 h2]
  exact congrArg f (Units.ext rfl)

theorem det_diagonal_units_ne_zero {x : LocalCorrespondence.LF} {m : ℕ} (a : Fin m → x.Kˣ) : (diagonal fun i => (a i : x.K)).det ≠ 0 := by
  rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (a i).ne_zero

end ArtinGaloisProofs.IwasawaIntegralRightInvariant

open ArtinGaloisProofs.IwasawaIntegralRightInvariant

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.iwasawaIntegrationFormula_holds₂ : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.SphericalIwasawaIntegrationFormula := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.SphericalIwasawaIntegrationFormula
  intro x D m f hf
  rw [LocalCorrespondence.iwasawaIntegral₂, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [eval_mul_integralGL hf _ (det_diagonal_units_ne_zero fun i => D.ϖ ^ a i)]
  rw [integral_const, Complex.real_smul, measureReal_def]
  ring
