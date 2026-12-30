import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.LocalBound
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.ProductOrthonormalSystem
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

theorem trace_pow_le {n : ℕ} {sp : Prop} (u : grp n sp) (m : ℕ) : ‖(u.val.val ^ m).trace‖ ≤ 2 * n + 1 := by
  have hU : u.val.val ^ m ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
    have : (u.val ^ m).val = u.val.val ^ m := by simp
    rw [← this]; exact (u.val ^ m).2
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => entry_norm_bound_of_unitary hU k k).trans ?_)
  simp

theorem smul_trace_pow_le {n : ℕ} {sp : Prop} (u : grp n sp) (z : Circle) (m : ℕ) :
    ‖(((z : ℂ) • u.val.val) ^ m).trace‖ ≤ 2 * n + 1 := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  exact trace_pow_le u m

variable {B : Base} (W : TowerWithFamilies B)

theorem x_le (i : W.Fam) (p : B.P) (g : W.K) : ‖W.x i p g‖ ≤ 2 * W.n + 2 := by
  have ht : ‖W.tracePowerAtPrime i p g‖ ≤ 2 * W.n + 1 := by
    unfold TowerWithFamilies.tracePowerAtPrime
    split_ifs
    · rw [Complex.norm_conj]; exact smul_trace_pow_le _ _ _
    · exact smul_trace_pow_le _ _ _
    · exact trace_pow_le _ _
  have hm : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hd : (1 : ℝ) ≤ Real.sqrt (deg p) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (p.1.2.2).pos
  unfold TowerWithFamilies.x
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_le_iff₀ (lt_of_lt_of_le one_pos hd)]
  calc ‖W.tracePowerAtPrime i p g - mu p‖ ≤ ‖W.tracePowerAtPrime i p g‖ + ‖(mu p : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * W.n + 2 := by linarith
    _ ≤ (2 * W.n + 2) * Real.sqrt (deg p) := le_mul_of_one_le_right (by positivity) hd

end ArtinGaloisProofs.hCS
