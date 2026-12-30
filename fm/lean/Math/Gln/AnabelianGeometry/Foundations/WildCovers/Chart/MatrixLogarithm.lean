import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.MatrixExponentialAdd

open Matrix

namespace PadicSections
namespace Y

section MatrixLogarithmIteration
variable {q : ℕ} [Fact q.Prime] {h : ℕ}

noncomputable def MatrixLogIterate (A : Matrix (Fin h) (Fin h) ℚ_[q]) :
    ℕ → Matrix (Fin h) (Fin h) ℚ_[q]
  | 0 => 0
  | k + 1 => MatrixLogIterate A k + (A * MatrixExpSeries (-MatrixLogIterate A k) - 1)

noncomputable def MatrixLogIterateDefect (A : Matrix (Fin h) (Fin h) ℚ_[q]) (k : ℕ) :
    Matrix (Fin h) (Fin h) ℚ_[q] :=
  A * MatrixExpSeries (-MatrixLogIterate A k) - 1

theorem matrixLogIterate_succ (A : Matrix (Fin h) (Fin h) ℚ_[q]) (k : ℕ) :
    MatrixLogIterate A (k + 1) = MatrixLogIterate A k + MatrixLogIterateDefect A k := rfl

theorem matrixLog_iteration_defect_le_sq (hq : q ≠ 2) {A S : Matrix (Fin h) (Fin h) ℚ_[q]} {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hqρ : (q : ℝ) * ρ ≤ 1) (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) (hSA : Commute S A)
    (hS : MatrixEntriesNormLe S ρ) (hD : MatrixEntriesNormLe (A * MatrixExpSeries (-S) - 1) r) :
    MatrixEntriesNormLe (A * MatrixExpSeries (-(S + (A * MatrixExpSeries (-S) - 1))) - 1) (r ^ 2) := by
  obtain ⟨D, hDd⟩ : ∃ D, D = A * MatrixExpSeries (-S) - 1 := ⟨_, rfl⟩
  rw [← hDd] at hD ⊢
  have hSE : Commute S (MatrixExpSeries (-S)) :=
    (commute_matrixExpSeries_left (Commute.neg_left (Commute.refl S))).symm
  have hSD : Commute S D := by
    rw [hDd]; exact (hSA.mul_right hSE).sub_right (Commute.one_right S)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hqr : (q : ℝ) * r ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hrρ (by linarith)) hqρ
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 hq1) hqr
  have hDρ : MatrixEntriesNormLe D ρ := matrixEntriesNormLe_mono hD hrρ
  have e1 : MatrixExpSeries (-(S + D)) = MatrixExpSeries (-S) * MatrixExpSeries (-D) := by
    rw [neg_add]
    exact matrixExpSeries_add_of_commute hq hρ0 hqρ (matrixEntriesNormLe_neg hS) (matrixEntriesNormLe_neg hDρ) hSD.neg_left.neg_right
  have hG := matrixExp_sub_one_sub_self_entries_le hq hr0 hqr (matrixEntriesNormLe_neg hD)
  obtain ⟨G, hGd⟩ : ∃ G, G = MatrixExpSeries (-D) - 1 - -D := ⟨_, rfl⟩
  rw [← hGd] at hG
  have e3 : MatrixExpSeries (-D) = 1 + -D + G := by rw [hGd]; abel
  have e4 : A * MatrixExpSeries (-S) = 1 + D := by rw [hDd]; abel
  have e2 : A * MatrixExpSeries (-(S + D)) - 1 = G - D * D + D * G := by
    rw [e1, ← mul_assoc, e4, e3]; noncomm_ring
  rw [e2]
  refine matrixEntriesNormLe_add (matrixEntriesNormLe_sub hG ?_) ?_
  · exact matrixEntriesNormLe_mono (matrixEntriesNormLe_mul hr0 hr0 hD hD) (le_of_eq (sq r).symm)
  · exact matrixEntriesNormLe_mono (matrixEntriesNormLe_mul hr0 (pow_nonneg hr0 2) hD hG)
      (mul_le_of_le_one_left (pow_nonneg hr0 2) hr1)

theorem matrixLogIterate_commute_and_norm_le (hq : q ≠ 2) {A : Matrix (Fin h) (Fin h) ℚ_[q]} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hqρ : (q : ℝ) * ρ ≤ 1) (hA : MatrixEntriesNormLe (A - 1) ρ) (k : ℕ) :
    (∀ Y, Commute A Y → Commute (MatrixLogIterate A k) Y) ∧ MatrixEntriesNormLe (MatrixLogIterate A k) ρ ∧
      MatrixEntriesNormLe (MatrixLogIterateDefect A k) (ρ * ((q : ℝ)⁻¹) ^ k) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hi0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.2 hq0.le
  have hi1 : (q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
  have hρq : ρ ≤ (q : ℝ)⁻¹ := by rw [← one_div, le_div_iff₀ hq0]; linarith
  induction k with
  | zero =>
    refine ⟨fun Y _ => Commute.zero_left Y, fun i j => by simp [MatrixLogIterate, hρ0], ?_⟩
    simp only [MatrixLogIterateDefect, MatrixLogIterate, neg_zero, matrixExpSeries_zero, mul_one, pow_zero]
    exact hA
  | succ k ih =>
    obtain ⟨hc, hS, hD⟩ := ih
    have hrk0 : 0 ≤ ρ * (q : ℝ)⁻¹ ^ k := mul_nonneg hρ0 (pow_nonneg hi0 k)
    have hrkρ : ρ * (q : ℝ)⁻¹ ^ k ≤ ρ := mul_le_of_le_one_right hρ0 (pow_le_one₀ hi0 hi1)
    refine ⟨fun Y hY => ?_, ?_, ?_⟩
    · rw [matrixLogIterate_succ]
      exact (hc Y hY).add_left
        ((hY.mul_left (commute_matrixExpSeries_left (hc Y hY).neg_left)).sub_left (Commute.one_left Y))
    · rw [matrixLogIterate_succ]; exact matrixEntriesNormLe_add hS (matrixEntriesNormLe_mono hD hrkρ)
    · have hst := matrixLog_iteration_defect_le_sq hq hρ0 hqρ hrk0 hrkρ (hc A (Commute.refl A)) hS hD
      unfold MatrixLogIterateDefect
      rw [matrixLogIterate_succ]
      refine matrixEntriesNormLe_mono hst ?_
      have hm := mul_le_mul_of_nonneg_left (hrkρ.trans hρq) hrk0
      calc (ρ * (q : ℝ)⁻¹ ^ k) ^ 2 = ρ * (q : ℝ)⁻¹ ^ k * (ρ * (q : ℝ)⁻¹ ^ k) := sq _
        _ ≤ ρ * (q : ℝ)⁻¹ ^ k * (q : ℝ)⁻¹ := hm
        _ = ρ * (q : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring

theorem newton_exists_matrixExpSeries_eq_of_sub_one_small (hq : q ≠ 2) {A : Matrix (Fin h) (Fin h) ℚ_[q]} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hqρ : (q : ℝ) * ρ ≤ 1) (hA : MatrixEntriesNormLe (A - 1) ρ) :
    ∃ N : Matrix (Fin h) (Fin h) ℚ_[q], MatrixExpSeries N = A ∧ MatrixEntriesNormLe N ρ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hi0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.2 hq0.le
  have hi1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  have hI := matrixLogIterate_commute_and_norm_le hq hρ0 hqρ hA
  have hr0 : ∀ k, 0 ≤ ρ * (q : ℝ)⁻¹ ^ k := fun k => mul_nonneg hρ0 (pow_nonneg hi0 k)
  have hrm : ∀ j k, ρ * (q : ℝ)⁻¹ ^ (j + k) ≤ ρ * (q : ℝ)⁻¹ ^ k := fun j k =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi0 hi1.le (by omega)) hρ0
  have hrρ : ∀ k, ρ * (q : ℝ)⁻¹ ^ k ≤ ρ := fun k =>
    mul_le_of_le_one_right hρ0 (pow_le_one₀ hi0 hi1.le)
  have hqr : ∀ k, (q : ℝ) * (ρ * (q : ℝ)⁻¹ ^ k) ≤ 1 := fun k =>
    le_trans (mul_le_mul_of_nonneg_left (hrρ k) hq0.le) hqρ
  have hrt : Filter.Tendsto (fun k => ρ * (q : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hi0 hi1).const_mul ρ
  have hDs : Summable (MatrixLogIterateDefect A) :=
    Pi.summable.2 fun i => Pi.summable.2 fun j =>
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by
        rw [Nat.cofinite_eq_atTop]; exact squeeze_zero_norm (fun k => (hI k).2.2 i j) hrt)
  obtain ⟨N, hNd⟩ : ∃ N, N = ∑' k, MatrixLogIterateDefect A k := ⟨_, rfl⟩
  have hseq : ∀ k, MatrixLogIterate A k = ∑ j ∈ Finset.range k, MatrixLogIterateDefect A j := by
    intro k
    induction k with
    | zero => simp [MatrixLogIterate]
    | succ k ih => rw [matrixLogIterate_succ, ih, Finset.sum_range_succ]
  have hR : ∀ k, N - MatrixLogIterate A k = ∑' j, MatrixLogIterateDefect A (j + k) := by
    intro k; rw [hseq, hNd, ← hDs.sum_add_tsum_nat_add k]; abel
  have hRle : ∀ k, MatrixEntriesNormLe (N - MatrixLogIterate A k) (ρ * (q : ℝ)⁻¹ ^ k) := fun k => by
    rw [hR]
    exact matrixEntriesNormLe_tsum (hr0 k) ((summable_nat_add_iff k).2 hDs)
      (fun j => matrixEntriesNormLe_mono (hI (j + k)).2.2 (hrm j k))
  have hNle : MatrixEntriesNormLe N ρ := by
    rw [hNd]; exact matrixEntriesNormLe_tsum hρ0 hDs (fun j => matrixEntriesNormLe_mono (hI j).2.2 (hrρ j))
  have hDc : ∀ Y, Commute A Y → ∀ k, Commute (MatrixLogIterateDefect A k) Y := fun Y hY k =>
    (hY.mul_left (commute_matrixExpSeries_left ((hI k).1 Y hY).neg_left)).sub_left (Commute.one_left Y)
  have hNc : ∀ Y, Commute A Y → Commute N Y := by
    intro Y hY
    show N * Y = Y * N
    rw [hNd, ← hDs.tsum_mul_right, ← hDs.tsum_mul_left]
    exact tsum_congr fun k => (hDc Y hY k).eq
  have key : ∀ k, MatrixEntriesNormLe (A * MatrixExpSeries (-N) - 1) (ρ * (q : ℝ)⁻¹ ^ k) := by
    intro k
    have hSR : Commute (MatrixLogIterate A k) (N - MatrixLogIterate A k) :=
      (hNc _ ((hI k).1 A (Commute.refl A)).symm).symm.sub_right (Commute.refl _)
    have e1 : MatrixExpSeries (-N) =
        MatrixExpSeries (-MatrixLogIterate A k) * MatrixExpSeries (-(N - MatrixLogIterate A k)) := by
      rw [show -N = -MatrixLogIterate A k + -(N - MatrixLogIterate A k) by abel]
      exact matrixExpSeries_add_of_commute hq hρ0 hqρ (matrixEntriesNormLe_neg (hI k).2.1)
        (matrixEntriesNormLe_neg (matrixEntriesNormLe_mono (hRle k) (hrρ k))) hSR.neg_left.neg_right
    have hF := matrixExp_sub_one_entries_le hq (hr0 k) (hqr k) (matrixEntriesNormLe_neg (hRle k))
    have hDk := (hI k).2.2
    have e4 : A * MatrixExpSeries (-MatrixLogIterate A k) = 1 + MatrixLogIterateDefect A k := by
      unfold MatrixLogIterateDefect; abel
    have e2 : A * MatrixExpSeries (-N) - 1 = MatrixLogIterateDefect A k + (MatrixExpSeries (-(N - MatrixLogIterate A k)) - 1)
        + MatrixLogIterateDefect A k * (MatrixExpSeries (-(N - MatrixLogIterate A k)) - 1) := by
      rw [e1, ← mul_assoc, e4]; noncomm_ring
    rw [e2]
    have hrr : ρ * (q : ℝ)⁻¹ ^ k * (ρ * (q : ℝ)⁻¹ ^ k) ≤ ρ * (q : ℝ)⁻¹ ^ k :=
      mul_le_of_le_one_right (hr0 k) (le_trans (le_mul_of_one_le_left (hr0 k)
        (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)) (hqr k))
    exact matrixEntriesNormLe_add (matrixEntriesNormLe_add hDk hF)
      (matrixEntriesNormLe_mono (matrixEntriesNormLe_mul (hr0 k) (hr0 k) hDk hF) hrr)
  have hAN : A * MatrixExpSeries (-N) = 1 := by
    have h0 : MatrixEntriesNormLe (A * MatrixExpSeries (-N) - 1) 0 := fun i j =>
      ge_of_tendsto' hrt (fun k => key k i j)
    exact sub_eq_zero.1 (matrixEntriesNormLe_zero_iff h0)
  refine ⟨N, ?_, hNle⟩
  calc MatrixExpSeries N = (A * MatrixExpSeries (-N)) * MatrixExpSeries N := by rw [hAN, one_mul]
    _ = A := by rw [mul_assoc, matrixExpSeries_neg_mul hq hρ0 hqρ hNle, mul_one]

end MatrixLogarithmIteration

end Y
end PadicSections
