import Gln.ArtinConjecture.GaloisFields.LFunctions.RankZeroTerm.EmptyConfiguration
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueExpansion
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankZeroBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGaloisProofs.EmptyConfigurationTerm

lemma th_pos' (R : ℕ) : 0 < th R := by unfold th; positivity

lemma th_le' (R : ℕ) : th R ≤ 1 := by
  unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]

lemma pow_cut (X r B O₁ : ℝ) (hX : 1 ≤ X) (hr : 0 ≤ r) (hB : 5 * (1 + (r + 6 / 5) * (1 + |O₁|)) ≤ B) :
    X ^ ((r + 1) * B) * (X ^ (r + 6 / 5)) ^ (1 + O₁ - B) ≤ X ^ (-1 : ℝ) := by
  have hX0 : 0 < X := by linarith
  rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
  refine Real.rpow_le_rpow_of_exponent_le hX ?_
  have h1 : (r + 6 / 5) * (1 + O₁) ≤ (r + 6 / 5) * (1 + |O₁|) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self O₁]) (by linarith)
  nlinarith

lemma pow_shift (Tt : ℝ) (N : ℕ) (hN : 0 < N) (hT : 1 ≤ Tt) (C₃ δ : ℝ) (hC : |C₃| ≤ δ * N) :
    Tt ^ C₃ * (Tt ^ N) ^ (-(2 * δ)) ≤ (Tt ^ N) ^ (-δ) := by
  have hT0 : 0 < Tt := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : Tt ^ C₃ = (Tt ^ N) ^ (C₃ / N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, mul_div_cancel₀ _ hN0.ne']
  have hX : 1 ≤ Tt ^ N := one_le_pow₀ hT
  rw [e, ← Real.rpow_add (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hX ?_
  have : C₃ / N ≤ δ := by
    rw [div_le_iff₀ hN0]; linarith [le_abs_self C₃]
  linarith

lemma norm_two_pi_inv (m : ℕ) : ‖((2 * Real.pi : ℂ) ^ m)⁻¹‖ ≤ 1 := by
  have h : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [norm_inv, norm_pow, h]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))

end ArtinGaloisProofs.RankZeroBound
