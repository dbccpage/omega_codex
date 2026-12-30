import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem norm_co_le_norm₂ (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem norm_laurent_const_le₃ (s : ℂ_[l]) : ‖L.c s‖ ≤ ‖s‖ :=
  (L.nr (L.c s) ‖s‖ (norm_nonneg _)).2 fun j i => by
    rw [L.cs]; split_ifs <;> simp

theorem eq_of_laurent_co_eq {x y : K} (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

def TateSeriesEval (z : K) (g : ℕ → ℂ_[l]) : K := ∑' n, L.c (g n) * z ^ n

variable [IsUltrametricDist K] [CompleteSpace K]

theorem norm_pow_le_one_of_norm_one_le₂ (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖z ^ n‖ ≤ 1 := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (z ^ n), norm_nonneg z])

theorem norm_const_mul_pow_le (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) (g : ℕ → ℂ_[l]) (n : ℕ) :
    ‖L.c (g n) * z ^ n‖ ≤ ‖g n‖ :=
  (norm_mul_le _ _).trans (by
    have := norm_pow_le_one_of_norm_one_le₂ h1 hz n
    have := norm_laurent_const_le₃ L (g n)
    nlinarith [norm_nonneg (L.c (g n)), norm_nonneg (z ^ n)])

theorem summable_const_mul_pow (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {g : ℕ → ℂ_[l]}
    (hg : Tendsto g atTop (nhds 0)) : Summable fun n => L.c (g n) * z ^ n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (norm_const_mul_pow_le L h1 hz g) (tendsto_zero_iff_norm_tendsto_zero.1 hg)

theorem norm_tateSeriesEval_le (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {g : ℕ → ℂ_[l]} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ n, ‖g n‖ ≤ B) : ‖TateSeriesEval L z g‖ ≤ B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB fun n => (norm_const_mul_pow_le L h1 hz g n).trans (h n)

theorem tateSeriesEval_add (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {g h : ℕ → ℂ_[l]}
    (hg : Tendsto g atTop (nhds 0)) (hh : Tendsto h atTop (nhds 0)) :
    TateSeriesEval L z (g + h) = TateSeriesEval L z g + TateSeriesEval L z h := by
  unfold TateSeriesEval
  rw [← (summable_const_mul_pow L h1 hz hg).tsum_add (summable_const_mul_pow L h1 hz hh)]
  congr 1; funext n; simp [add_mul]

theorem tateSeriesEval_const_mul (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {g : ℕ → ℂ_[l]}
    (hg : Tendsto g atTop (nhds 0)) (c : ℂ_[l]) :
    TateSeriesEval L z (fun n => c * g n) = L.c c * TateSeriesEval L z g := by
  unfold TateSeriesEval
  rw [← (summable_const_mul_pow L h1 hz hg).tsum_mul_left]
  congr 1; funext n; rw [map_mul, mul_assoc]

theorem tateSeriesEval_neg (z : K) (g : ℕ → ℂ_[l]) :
    TateSeriesEval L z (-g) = -TateSeriesEval L z g := by
  unfold TateSeriesEval
  rw [← tsum_neg]
  congr 1; funext n; simp

theorem tateSeriesEval_sub (h1 : ‖(1 : K)‖ ≤ 1) {z : K} (hz : ‖z‖ ≤ 1) {g h : ℕ → ℂ_[l]}
    (hg : Tendsto g atTop (nhds 0)) (hh : Tendsto h atTop (nhds 0)) :
    TateSeriesEval L z (g - h) = TateSeriesEval L z g - TateSeriesEval L z h := by
  have hh' : Tendsto (-h) atTop (nhds 0) := by
    have := hh.neg; rw [neg_zero] at this; exact this
  rw [sub_eq_add_neg, tateSeriesEval_add L h1 hz hg hh', tateSeriesEval_neg, ← sub_eq_add_neg]

theorem tateSeriesEval_coeff_polynomial (z : K) (P : Polynomial ℂ_[l]) :
    TateSeriesEval L z (fun n => P.coeff n) = P.eval₂ L.c z := by
  unfold TateSeriesEval
  rw [Polynomial.eval₂_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  show L.c (P.coeff n) * z ^ n = 0
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
end
end PadicSections.G.LocalCurveModels
