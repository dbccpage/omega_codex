import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.PointwiseIdentity
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

theorem continuous_rowUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) : Continuous (fun z : Fin r → x.K => lowerUnipotentRow n r j z) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [lowerUnipotentRow, Matrix.of_apply]
  by_cases h1 : i = c
  · simp only [h1, if_true]; exact continuous_const
  · simp only [h1, if_false]
    by_cases h2 : i.val + 1 = j ∧ c.val < r
    · simp only [h2, and_self, dite_true]; exact continuous_apply _
    · simp only [h2, dite_false]; exact continuous_const

theorem isUnit_det_rowUnipotent {x : LocalCorrespondence.LF} (n r j : ℕ) (hrj : r < j) (z : Fin r → x.K) : IsUnit (lowerUnipotentRow n r j z).det := by
  have h := rowUnipotent_mul_rowUnipotent n r j hrj z (-z)
  rw [add_neg_cancel, rowUnipotent_zero n r j hrj] at h
  exact IsUnit.of_mul_eq_one (lowerUnipotentRow n r j (-z)).det (by rw [← det_mul, h, det_one])

theorem const_real (d A B : ℝ) (hd : 0 < d) (hA : 0 < A) (hB : 0 < B) (r m : ℕ) :
    ((d ^ (-(1 / 2 : ℝ))) ^ r * (d ^ (-(1 / 2 : ℝ))) ^ m * (A⁻¹ * B⁻¹))⁻¹ =
      A * B * d ^ (((0 : ℤ) : ℝ) + ((r + m : ℕ) : ℝ) / 2) := by
  have e : (d ^ (-(1 / 2 : ℝ))) ^ r * (d ^ (-(1 / 2 : ℝ))) ^ m = (d ^ (((0 : ℤ) : ℝ) + ((r + m : ℕ) : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, ← Real.rpow_add hd,
      ← Real.rpow_neg hd.le]
    congr 1
    push_cast
    ring
  rw [e, mul_inv, inv_inv, mul_inv, inv_inv, inv_inv]
  ring

end ArtinGaloisProofs.StepLeftSideReduction
