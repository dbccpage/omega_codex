import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.MatrixExponential

open Matrix
namespace PadicSections
namespace Y
theorem nonarchimedeanRing_matrix {K : Type*} [NormedField K] [IsUltrametricDist K] (h : ℕ) :
    NonarchimedeanRing (Matrix (Fin h) (Fin h) K) where
  is_nonarchimedean := by
    let _i1 : NormedAddCommGroup (Matrix (Fin h) (Fin h) K) := Matrix.normedAddCommGroup
    have _i2 : IsUltrametricDist (Matrix (Fin h) (Fin h) K) :=
      inferInstanceAs (IsUltrametricDist (Fin h → Fin h → K))
    exact (IsUltrametricDist.nonarchimedeanAddGroup (M := Matrix (Fin h) (Fin h) K)).is_nonarchimedean
variable {q : ℕ} [Fact q.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[q] K] [CharZero K] {h : ℕ}

theorem inv_factorial_smul_add_pow_eq_sum_antidiagonal (X Y : Matrix (Fin h) (Fin h) K) (hXY : Commute X Y) (n : ℕ) :
    ((n.factorial : K))⁻¹ • (X + Y) ^ n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (((kl.1.factorial : K))⁻¹ • X ^ kl.1) * (((kl.2.factorial : K))⁻¹ • Y ^ kl.2) := by
  rw [hXY.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl (fun kl hkl => ?_)
  obtain ⟨a, b⟩ := kl
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  simp only at hkl ⊢
  subst hkl
  have ha : (a.factorial : K) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hb : (b.factorial : K) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have hc : (((a + b).choose a : ℕ) : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have e : (((a + b).choose a : ℕ) : K) * (a.factorial : K) * (b.factorial : K) =
      ((a + b).factorial : K) := by
    rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial a b
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, smul_mul_smul_comm]
  congr 1
  rw [← e]; field_simp

theorem matrixExpSeries_add_of_commute (hq : q ≠ 2) {X Y : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hqr : (q : ℝ) * r ≤ 1) (hX : MatrixEntriesNormLe X r) (hY : MatrixEntriesNormLe Y r) (hXY : Commute X Y) :
    MatrixExpSeries (X + Y) = MatrixExpSeries X * MatrixExpSeries Y := by
  have hsX := summable_inv_factorial_smul_matrix_pow (q := q) hq hr hqr hX
  have hsY := summable_inv_factorial_smul_matrix_pow (q := q) hq hr hqr hY
  have hfg := @Summable.mul_of_nonarchimedean _ _ _ _ _ _ (nonarchimedeanRing_matrix (K := K) h) _ _ hsX hsY
  unfold MatrixExpSeries
  rw [hsX.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsY hfg]
  exact tsum_congr (inv_factorial_smul_add_pow_eq_sum_antidiagonal X Y hXY)
theorem matrixExpSeries_neg_mul (hq : q ≠ 2) {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hqr : (q : ℝ) * r ≤ 1) (hX : MatrixEntriesNormLe X r) : MatrixExpSeries (-X) * MatrixExpSeries X = 1 := by
  rw [← matrixExpSeries_add_of_commute hq hr hqr (matrixEntriesNormLe_neg hX) hX (Commute.neg_left (Commute.refl X)),
    neg_add_cancel, matrixExpSeries_zero]

theorem matrixExpSeries_map_algebraMap {h' : ℕ} (X : Matrix (Fin h') (Fin h') ℚ_[q])
    (hs : Summable (fun n : ℕ => ((n.factorial : ℚ_[q]))⁻¹ • X ^ n)) :
    (MatrixExpSeries X).map (algebraMap ℚ_[q] ℂ_[q]) = MatrixExpSeries (X.map (algebraMap ℚ_[q] ℂ_[q])) := by
  have hc : Continuous ((algebraMap ℚ_[q] ℂ_[q]).mapMatrix :
      Matrix (Fin h') (Fin h') ℚ_[q] →+* Matrix (Fin h') (Fin h') ℂ_[q]) :=
    continuous_id.matrix_map (continuous_algebraMap ℚ_[q] ℂ_[q])
  have e := hs.map_tsum ((algebraMap ℚ_[q] ℂ_[q]).mapMatrix) hc
  simp only [RingHom.mapMatrix_apply] at e
  unfold MatrixExpSeries
  rw [e]
  congr 1; funext n
  have hp : (X ^ n).map (algebraMap ℚ_[q] ℂ_[q]) = (X.map (algebraMap ℚ_[q] ℂ_[q])) ^ n := by
    simpa using ((algebraMap ℚ_[q] ℂ_[q]).mapMatrix (m := Fin h')).map_pow X n
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast]
  rw [← hp, Matrix.map_apply]
end Y
end PadicSections
