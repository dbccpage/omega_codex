import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

open Matrix

namespace PadicSections
namespace Y

section MatrixEntryBounds₃
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {h : ℕ}

def MatrixEntriesNormLe (X : Matrix (Fin h) (Fin h) K) (r : ℝ) : Prop := ∀ i j, ‖X i j‖ ≤ r

noncomputable def MatrixExpSeries (X : Matrix (Fin h) (Fin h) K) : Matrix (Fin h) (Fin h) K :=
  ∑' k : ℕ, ((k.factorial : K))⁻¹ • X ^ k

theorem matrixEntriesNormLe_mono {X : Matrix (Fin h) (Fin h) K} {r s : ℝ} (hX : MatrixEntriesNormLe X r)
    (hrs : r ≤ s) : MatrixEntriesNormLe X s := fun i j => (hX i j).trans hrs

theorem matrixEntriesNormLe_add {X Y : Matrix (Fin h) (Fin h) K} {r : ℝ} (hX : MatrixEntriesNormLe X r)
    (hY : MatrixEntriesNormLe Y r) : MatrixEntriesNormLe (X + Y) r := fun i j => by
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

theorem matrixEntriesNormLe_neg {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hX : MatrixEntriesNormLe X r) :
    MatrixEntriesNormLe (-X) r := fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hX i j

theorem matrixEntriesNormLe_sub {X Y : Matrix (Fin h) (Fin h) K} {r : ℝ} (hX : MatrixEntriesNormLe X r)
    (hY : MatrixEntriesNormLe Y r) : MatrixEntriesNormLe (X - Y) r := by
  rw [sub_eq_add_neg]; exact matrixEntriesNormLe_add hX (matrixEntriesNormLe_neg hY)

theorem matrixEntriesNormLe_mul {X Y : Matrix (Fin h) (Fin h) K} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hX : MatrixEntriesNormLe X r) (hY : MatrixEntriesNormLe Y s) : MatrixEntriesNormLe (X * Y) (r * s) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs)
    (fun k _ => by rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) hr)

theorem matrixEntriesNormLe_one : MatrixEntriesNormLe (1 : Matrix (Fin h) (Fin h) K) 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem matrixEntriesNormLe_pow {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hX : MatrixEntriesNormLe X r) (n : ℕ) : MatrixEntriesNormLe (X ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using matrixEntriesNormLe_one
  | succ n ih => rw [pow_succ, pow_succ]; exact matrixEntriesNormLe_mul (pow_nonneg hr n) hr ih hX

theorem matrixEntriesNormLe_smul {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (c : K) (hX : MatrixEntriesNormLe X r) :
    MatrixEntriesNormLe (c • X) (‖c‖ * r) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _)

theorem matrixEntriesNormLe_zero_iff {X : Matrix (Fin h) (Fin h) K} (hX : MatrixEntriesNormLe X 0) : X = 0 := by
  ext i j; exact norm_le_zero_iff.1 (hX i j)

theorem matrixEntriesNormLe_tsum {f : ℕ → Matrix (Fin h) (Fin h) K} {C : ℝ} (hC : 0 ≤ C)
    (hf : Summable f) (hb : ∀ n, MatrixEntriesNormLe (f n) C) : MatrixEntriesNormLe (∑' n, f n) C := by
  intro i j
  have hi : Summable (fun n => f n i) := Pi.summable.1 hf i
  have hij : Summable (fun n => f n i j) := Pi.summable.1 hi j
  have e : (∑' n, f n) i j = ∑' n, f n i j := by
    have h1 := Pi.tsum_apply (f := fun n => (f n : Fin h → Fin h → K)) (x := i) hf
    have h2 := Pi.tsum_apply (f := fun n => f n i) (x := j) hi
    exact (congrFun h1 j).trans h2
  rw [e]
  have hm : ∑' n, f n i j ∈ Metric.closedBall (0 : K) C :=
    Metric.isClosed_closedBall.mem_of_tendsto hij.hasSum (Filter.Eventually.of_forall fun s => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun n _ => hb n i j))
  rwa [Metric.mem_closedBall, dist_zero_right] at hm

theorem matrixExpSeries_zero : MatrixExpSeries (0 : Matrix (Fin h) (Fin h) K) = 1 := by
  unfold MatrixExpSeries
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, smul_zero])]
  simp

theorem commute_matrixExpSeries_left {X Y : Matrix (Fin h) (Fin h) K} (hXY : Commute X Y) :
    Commute (MatrixExpSeries X) Y := by
  unfold MatrixExpSeries
  by_cases hs : Summable (fun k : ℕ => ((k.factorial : K))⁻¹ • X ^ k)
  · unfold Commute SemiconjBy
    rw [← hs.tsum_mul_right, ← hs.tsum_mul_left]
    congr 1; funext n
    rw [smul_mul_assoc, mul_smul_comm, (hXY.pow_left n).eq]
  · rw [tsum_eq_zero_of_not_summable hs]; exact Commute.zero_left Y

end MatrixEntryBounds₃

section MatrixExpPadicBounds
variable {q : ℕ} [Fact q.Prime]

theorem norm_inv_factorial_eq_pow_padicValNat {K : Type*} [NormedField K] [NormedAlgebra ℚ_[q] K] (n : ℕ) :
    ‖((n.factorial : K))⁻¹‖ = (q : ℝ) ^ (padicValNat q n.factorial) := by
  have h0 : (n.factorial : ℚ_[q]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[q] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation h0, Padic.valuation_natCast, _root_.zpow_neg, inv_inv, zpow_natCast]

theorem padicValNat_factorial_succ_le (n : ℕ) : padicValNat q (n + 1).factorial ≤ n := by
  have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q (n := n + 1) (by omega)
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h2 : padicValNat q (n + 1).factorial ≤ (q - 1) * padicValNat q (n + 1).factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem padicValNat_factorial_add_two_le (hq : q ≠ 2) (n : ℕ) : padicValNat q (n + 2).factorial ≤ n := by
  have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q (n := n + 2) (by omega)
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h2 : 2 * padicValNat q (n + 2).factorial ≤ (q - 1) * padicValNat q (n + 2).factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem two_mul_padicValNat_factorial_le (hq : q ≠ 2) (n : ℕ) : 2 * padicValNat q n.factorial ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero q (n := n) (by omega)
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h2 : 2 * padicValNat q n.factorial ≤ (q - 1) * padicValNat q n.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end MatrixExpPadicBounds

theorem pow_mul_pow_succ_le_of_mul_le_one {Q r : ℝ} {v n : ℕ} (hQ : 1 ≤ Q) (hr : 0 ≤ r) (hQr : Q * r ≤ 1)
    (hv : v ≤ n) : Q ^ v * r ^ (n + 1) ≤ r := by
  have h1 : Q ^ v ≤ Q ^ n := pow_le_pow_right₀ hQ hv
  have h2 : (Q * r) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) hr) hQr
  calc Q ^ v * r ^ (n + 1) ≤ Q ^ n * r ^ (n + 1) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
    _ = (Q * r) ^ n * r := by ring
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right h2 hr
    _ = r := one_mul r

theorem pow_mul_pow_add_two_le_sq {Q r : ℝ} {v n : ℕ} (hQ : 1 ≤ Q) (hr : 0 ≤ r) (hQr : Q * r ≤ 1)
    (hv : v ≤ n) : Q ^ v * r ^ (n + 2) ≤ r ^ 2 := by
  have h1 : Q ^ v ≤ Q ^ n := pow_le_pow_right₀ hQ hv
  have h2 : (Q * r) ^ n ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) hr) hQr
  calc Q ^ v * r ^ (n + 2) ≤ Q ^ n * r ^ (n + 2) :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
    _ = (Q * r) ^ n * r ^ 2 := by ring
    _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hr _)
    _ = r ^ 2 := one_mul _

theorem tendsto_pow_mul_pow_zero_of_two_mul_le {Q r : ℝ} (v : ℕ → ℕ) (hQ : 1 < Q) (hr : 0 ≤ r) (hQr : Q * r ≤ 1)
    (hv : ∀ n, 2 * v n ≤ n) :
    Filter.Tendsto (fun n => Q ^ (v n) * r ^ n) Filter.atTop (nhds 0) := by
  have hQ0 : 0 < Q := by linarith
  have hi0 : 0 ≤ Q⁻¹ := inv_nonneg.2 hQ0.le
  have hi1 : Q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ
  have hrQ : r ≤ Q⁻¹ := by rw [← one_div, le_div_iff₀ hQ0]; linarith
  have key : ∀ a b : ℕ, Q ^ a * (Q⁻¹) ^ (b + a) = (Q⁻¹) ^ b := by
    intro a b; rw [pow_add, inv_pow Q a]; field_simp
  have hb : ∀ n, Q ^ (v n) * r ^ n ≤ (Q⁻¹) ^ (n / 2) := by
    intro n
    have hn : n = (n - v n) + v n := by have := hv n; omega
    calc Q ^ (v n) * r ^ n ≤ Q ^ (v n) * (Q⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrQ n) (pow_nonneg hQ0.le _)
      _ = (Q⁻¹) ^ (n - v n) := by rw [← key (v n) (n - v n), ← hn]
      _ ≤ (Q⁻¹) ^ (n / 2) := pow_le_pow_of_le_one hi0 hi1.le (by have := hv n; omega)
  refine squeeze_zero (fun n => mul_nonneg (pow_nonneg hQ0.le _) (pow_nonneg hr _)) hb ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hi0 hi1).comp
    (Nat.tendsto_div_const_atTop two_ne_zero)

section MatrixExpSeriesIdentities
variable {q : ℕ} [Fact q.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [NormedAlgebra ℚ_[q] K] {h : ℕ}

theorem matrixEntriesNormLe_term {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hX : MatrixEntriesNormLe X r) (n : ℕ) :
    MatrixEntriesNormLe (((n.factorial : K))⁻¹ • X ^ n)
      ((q : ℝ) ^ padicValNat q n.factorial * r ^ n) := by
  have := matrixEntriesNormLe_smul ((n.factorial : K))⁻¹ (matrixEntriesNormLe_pow hr hX n)
  rwa [norm_inv_factorial_eq_pow_padicValNat (q := q)] at this

theorem summable_inv_factorial_smul_matrix_pow (hq : q ≠ 2) {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hqr : (q : ℝ) * r ≤ 1) (hX : MatrixEntriesNormLe X r) :
    Summable (fun n : ℕ => ((n.factorial : K))⁻¹ • X ^ n) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have ht := tendsto_pow_mul_pow_zero_of_two_mul_le (fun n => padicValNat q n.factorial) hq1 hr hqr (two_mul_padicValNat_factorial_le hq)
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun n => matrixEntriesNormLe_term (q := q) hr hX n i j) ht

theorem matrixExp_sub_one_entries_le (hq : q ≠ 2) {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hqr : (q : ℝ) * r ≤ 1) (hX : MatrixEntriesNormLe X r) : MatrixEntriesNormLe (MatrixExpSeries X - 1) r := by
  have hs := summable_inv_factorial_smul_matrix_pow hq hr hqr hX
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  unfold MatrixExpSeries
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
  exact matrixEntriesNormLe_tsum hr ((summable_nat_add_iff 1).2 hs) (fun n =>
    matrixEntriesNormLe_mono (matrixEntriesNormLe_term (q := q) hr hX (n + 1))
      (pow_mul_pow_succ_le_of_mul_le_one hq1 hr hqr (padicValNat_factorial_succ_le n)))

theorem matrixExp_sub_one_sub_self_entries_le (hq : q ≠ 2) {X : Matrix (Fin h) (Fin h) K} {r : ℝ} (hr : 0 ≤ r)
    (hqr : (q : ℝ) * r ≤ 1) (hX : MatrixEntriesNormLe X r) :
    MatrixEntriesNormLe (MatrixExpSeries X - 1 - X) (r ^ 2) := by
  have hs := summable_inv_factorial_smul_matrix_pow hq hr hqr hX
  have hs1 := (summable_nat_add_iff 1).2 hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  unfold MatrixExpSeries
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, zero_add,
    Nat.factorial_one, pow_one]
  rw [show ∀ a : Matrix (Fin h) (Fin h) K, 1 + (X + a) - 1 - X = a from fun a => by abel]
  exact matrixEntriesNormLe_tsum (pow_nonneg hr 2) ((summable_nat_add_iff 2).2 hs) (fun n =>
      matrixEntriesNormLe_mono (matrixEntriesNormLe_term (q := q) hr hX (n + 2))
        (pow_mul_pow_add_two_le_sq hq1 hr hqr (padicValNat_factorial_add_two_le hq n)))

end MatrixExpSeriesIdentities

end Y
end PadicSections
