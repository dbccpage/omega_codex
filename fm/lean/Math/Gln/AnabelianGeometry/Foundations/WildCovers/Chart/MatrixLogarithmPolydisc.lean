import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.MatrixLogarithm

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

theorem matrixLogExists_holds : MatrixLogExists := by
  intro q _ h m hq hm A M hA
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (q : ℝ) ^ (-(m : ℤ)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact zpow_nonneg hq0.le _
  have hqρ : (q : ℝ) * ρ ≤ 1 := by
    rw [hρ, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ hq1 (by omega)
  have hAQ : (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]).mapMatrix A - 1 =
      (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]).mapMatrix (((q : ℤ_[q]) ^ m) • M) := by
    rw [hA, map_add, map_one, add_sub_cancel_left]
  have hle : MatrixEntriesNormLe ((PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]).mapMatrix A - 1) ρ := by
    rw [hAQ]; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have hn : ∀ x : ℤ_[q], ‖(PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]) x‖ = ‖x‖ :=
      fun x => PadicInt.norm_def.symm
    rw [hn, norm_mul, PadicInt.norm_p_pow, ← hρ]
    exact mul_le_of_le_one_right hρ0 (PadicInt.norm_le_one _)
  obtain ⟨N, hEN, hNle⟩ := newton_exists_matrixExpSeries_eq_of_sub_one_small hq hρ0 hqρ hle
  refine ⟨N, ?_, fun i j => hρ ▸ hNle i j⟩
  have hs := summable_inv_factorial_smul_matrix_pow (K := ℚ_[q]) hq hρ0 hqρ hNle
  have e := matrixExpSeries_map_algebraMap N hs
  rw [hEN, RingHom.mapMatrix_apply] at e
  show A.map PadicIntToPadicComplex₇ = MatrixExpSeries (N.map (algebraMap ℚ_[q] ℂ_[q]))
  rw [← e]
  ext i j
  rfl

theorem expFlowPreservesPolydisc_holds : ExpFlowPreservesPolydisc := by
  intro q _ h hq e0 ε N hε hε1 hN s hs om hom
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : 0 ≤ ε / q := div_nonneg hε.le hq0.le
  have hqr : (q : ℝ) * (ε / q) ≤ 1 := by rw [mul_div_cancel₀ ε hq0.ne']; exact hε1
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = s • N.map (algebraMap ℚ_[q] ℂ_[q]) := ⟨_, rfl⟩
  have hY : MatrixEntriesNormLe Y (ε / q) := by
    intro i j
    rw [hYd, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, norm_algebraMap']
    calc ‖s‖ * ‖N i j‖ ≤ 1 * (ε / q) := mul_le_mul hs (hN i j) (norm_nonneg _) zero_le_one
      _ = ε / q := one_mul _
  have hT := matrixExp_sub_one_entries_le hq hr0 hqr hY
  have hom1 : ∀ l, ‖om l‖ ≤ 1 := by
    intro l
    have h1 : ‖PadicIntToPadicComplex₇ (e0 l)‖ ≤ 1 := by
      show ‖algebraMap ℚ_[q] ℂ_[q] ((e0 l : ℚ_[q]))‖ ≤ 1
      rw [norm_algebraMap', ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
    have h2 := IsUltrametricDist.norm_add_le_max (om l - PadicIntToPadicComplex₇ (e0 l)) (PadicIntToPadicComplex₇ (e0 l))
    rw [sub_add_cancel] at h2
    exact h2.trans (max_le ((hom l).trans hε1) h1)
  intro j
  rw [← hYd]
  show ‖(MatrixExpSeries Y *ᵥ om) j - PadicIntToPadicComplex₇ (e0 j)‖ ≤ ε
  have e : MatrixExpSeries Y *ᵥ om = om + (MatrixExpSeries Y - 1) *ᵥ om := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [e, Pi.add_apply, add_sub_right_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hom j) ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le (fun l _ => by
    rw [norm_mul]
    calc ‖(MatrixExpSeries Y - 1) j l‖ * ‖om l‖ ≤ (ε / q) * 1 :=
          mul_le_mul (hT j l) (hom1 l) (norm_nonneg _) hr0
      _ ≤ ε := by rw [mul_one]; exact div_le_self hε.le hq1)

end Y
end PadicSections
