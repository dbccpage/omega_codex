import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.FamilyHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ComponentEdges
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma rpow_le_one_of_one_le_of_exp_nonpos {τ a : ℝ} (hτ : 1 ≤ τ) (ha : a ≤ 0) : τ ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ ha

lemma powers_le (hAx : W.Ax c) (he : ArtinGaloisProofs.IdlePieceBound.Env W c i) {q : ℝ} (hq : 0 ≤ q)
    (hN1 : 2 + q * (2 * c.A + 1) ≤ W.N) (hN2 : 2 + q * (2 * c.A + 2) ≤ W.N * ((c.A + 3) * c.y)) :
    W.X i ^ (((c.A - 1 : ℕ) : ℝ) * c.y) * W.X i ^ (-(c.A : ℝ)) * W.T i ^ (2 + q * (2 * c.A + 1)) ≤ 1 ∧
    W.X i ^ (((c.A - 1 : ℕ) : ℝ) * c.y) * W.X i ^ (-((c.R + 1 : ℕ) : ℝ) * (W.ι i + c.y)) *
      W.T i ^ (2 + q * (2 * c.A + 2)) ≤ 1 := by
  have hT1 : 1 ≤ W.T i := by linarith [hAx.T1 i]
  have hT0 : 0 < W.T i := by linarith
  have hy := ArtinGaloisProofs.IdlePieceBound.y_pos (c := c)
  have hy1 : c.y ≤ 1 := by
    have := ArtinGaloisProofs.IdlePieceBound.theta_le (c := c); have := ArtinGaloisProofs.IdlePieceBound.y_eq (c := c); linarith
  have hA : (1 : ℝ) ≤ c.A := by exact_mod_cast hAx.A1.1
  have hA1 : (((c.A - 1 : ℕ) : ℝ)) = (c.A : ℝ) - 1 := by
    rw [Nat.cast_sub (by exact_mod_cast hA)]; simp
  have hR : ((c.R + 1 : ℕ) : ℝ) = 2 * c.A + 2 := by simp [Consts.R]; ring
  have hι := he.hi
  have hN0 : (0 : ℝ) ≤ W.N := Nat.cast_nonneg _
  simp only [ArtinGaloisProofs.IdlePieceBound.X_rpow hAx]
  rw [hA1, hR]
  constructor
  · rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    apply rpow_le_one_of_one_le_of_exp_nonpos hT1
    have : ((c.A : ℝ) - 1) * c.y - c.A ≤ -1 := by nlinarith
    nlinarith
  · rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    apply rpow_le_one_of_one_le_of_exp_nonpos hT1
    have : (2 * (c.A : ℝ) + 2) * (W.ι i + c.y) ≥ (2 * c.A + 2) * c.y := by nlinarith
    nlinarith

end ArtinGaloisProofs.A6High
