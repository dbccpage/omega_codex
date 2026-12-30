import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.Part06
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem residue_formula (hN1 : N1) (hN3 : N3) (hW1 : W1) (hL1 : L1) (hL3 : L3) (hR1 : R1) (hO2 : O2) : O4 := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w ω J J' hAl hOm hIs z γ hz
  obtain ⟨M, hM⟩ := norm_polarCoeff_log_sub_residue_le hN1 hN3 hW1 hL1 hL3 hR1 hO2 T W α w ω J J' hAl hOm hIs γ
  exact sub_eq_zero.mp (eq_zero_of_norm_le_mul_inv_prime_pow (l := l) _ M (hM z hz))

end PadicSections.G.LocalCurveModels
