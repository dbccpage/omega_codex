import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.IntegerNormBound
noncomputable section
open Filter Topology Classical PadicSections.G.LtL_L1_A Finset
namespace PadicSections.G.LtL_L1_C
open PadicSections.G.LocalCurveModels

variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_neg_eq_zero_of_polar_eq_zero {x : K} (hx : po (L.co x) = 0) (j : Fin (r + 1)) {i : ℤ} (hi : i < 0) :
    L.co x j i = 0 := by
  have h := congrFun hx (j, (-i - 1).toNat)
  simp only [po, Pi.zero_apply] at h
  rwa [Int.toNat_of_nonneg (by omega), show -(-i - 1 + 1) = i by ring] at h

theorem coeff_mul_neg_eq_zero_of_polar_eq_zero {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) (j : Fin (r + 1))
    {n : ℤ} (hn : n < 0) : L.co (x * y) j n = 0 := by
  rw [laurentCoeff_mul_eq_tsum]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  by_cases hi : i < 0
  · rw [coeff_neg_eq_zero_of_polar_eq_zero L hx j hi, zero_mul]
  · rw [coeff_neg_eq_zero_of_polar_eq_zero L hy j (by omega : n - i < 0), mul_zero]

theorem polar_mul_eq_zero {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) : po (L.co (x * y)) = 0 :=
  funext fun p => coeff_mul_neg_eq_zero_of_polar_eq_zero L hx hy p.1 (by omega)

theorem coeff_mul_eq_sum_antidiagonal_of_polar_eq_zero {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) (j : Fin (r + 1)) (n : ℕ) :
    L.co (x * y) j n = ∑ kl ∈ antidiagonal n, L.co x j kl.1 * L.co y j kl.2 := by
  rw [laurentCoeff_mul_eq_tsum]
  have hnot : ∀ b ∉ (antidiagonal n).image (fun kl : ℕ × ℕ => (kl.1 : ℤ)),
      L.co x j b * L.co y j ((n : ℤ) - b) = 0 := by
    intro b hb
    by_cases h0 : b < 0
    · rw [coeff_neg_eq_zero_of_polar_eq_zero L hx j h0, zero_mul]
    by_cases h1 : (n : ℤ) < b
    · rw [coeff_neg_eq_zero_of_polar_eq_zero L hy j (by omega : (n : ℤ) - b < 0), mul_zero]
    exfalso
    apply hb
    rw [mem_image]
    refine ⟨(b.toNat, n - b.toNat), ?_, ?_⟩
    · rw [HasAntidiagonal.mem_antidiagonal]; omega
    · simp only; omega
  rw [tsum_eq_sum hnot, sum_image]
  · refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [show (n : ℤ) - (kl.1 : ℤ) = (kl.2 : ℤ) by omega]
  · intro a ha b hb hab
    rw [mem_coe, HasAntidiagonal.mem_antidiagonal] at ha hb
    simp only [Nat.cast_inj] at hab
    ext <;> omega

theorem norm_pow_le_of_norm_one_le (h1 : ‖(1 : S)‖ ≤ 1) (z : S) (k : ℕ) : ‖z ^ k‖ ≤ ‖z‖ ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem summable_norm_coeff_mul_pow₂ (x : K) (j : Fin (r + 1)) {z : S} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ => ‖L.co x j k * z ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖x‖)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (norm_laurentCoeff_le L x j _) (norm_pow_le_of_norm_one_le L.ul.2.2 z k) (norm_nonneg _) (norm_nonneg _))

theorem laurentEval_mul_of_polar_eq_zero {x y : K} (hx : po (L.co x) = 0) (hy : po (L.co y) = 0) (j : Fin (r + 1)) {z : S}
    (hz : ‖z‖ < 1) : L.ev (x * y) j z = L.ev x j z * L.ev y j z := by
  have := L.ul.2.1
  unfold Lr.ev
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow₂ L x j hz) (summable_norm_coeff_mul_pow₂ L y j hz)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul_eq_sum_antidiagonal_of_polar_eq_zero L hx hy, sum_mul]
  refine sum_congr rfl fun kl hkl => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

end PadicSections.G.LtL_L1_C
