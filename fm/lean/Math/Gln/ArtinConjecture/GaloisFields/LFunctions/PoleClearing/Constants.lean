import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.ExponentialBound
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

def PoleClearingExponent (h R : ℕ) (C1 Cc : ℝ) : ℝ :=
  4 * R * (h + 1 + 2 * R) + 4 * R * (h + 1 + 2 * R) * h + (1 + 2 * C1) * max Cc 0 * h * R +
    max Cc 0 * h * R + max Cc 0 * R + 1

def Kf (h R : ℕ) (q : ℂ[X]) (Kb Cc : ℝ) : ℝ :=
  max (‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) * max Kb 0 * 10 ^ max Cc 0) 1 ^ (h * R) *
  max (‖q.leadingCoeff‖⁻¹ * Real.exp (2 * q.natDegree) *
    ((∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖) * 3 ^ q.natDegree)) 1 ^ R

theorem one_le_Cf (h R : ℕ) (C1 Cc : ℝ) (hC1 : 0 ≤ C1) : 1 ≤ PoleClearingExponent h R C1 Cc := by
  unfold PoleClearingExponent
  have : 0 ≤ 4 * (R : ℝ) * (h + 1 + 2 * R) + 4 * R * (h + 1 + 2 * R) * h + (1 + 2 * C1) * max Cc 0 * h * R +
    max Cc 0 * h * R + max Cc 0 * R := by positivity
  linarith

theorem Kf_one (h R : ℕ) (q : ℂ[X]) (Kb Cc : ℝ) : 1 ≤ Kf h R q Kb Cc :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) (one_le_pow₀ (le_max_right _ _))

end ArtinGaloisProofs.BlockClearingProof
