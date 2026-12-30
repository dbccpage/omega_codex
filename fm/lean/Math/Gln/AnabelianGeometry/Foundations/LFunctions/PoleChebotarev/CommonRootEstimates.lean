import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem add_ne_zero_of_norm_lt {l : ℕ} [Fact l.Prime] (x y : EllAdicAlgClosure l) (h : ‖y‖ < ‖x‖) : x + y ≠ 0 := by
  intro h0
  have : y = -x := by linear_combination h0
  rw [this, norm_neg] at h
  exact lt_irrefl _ h

theorem norm_eq_one_of_pow_root_quadratic {l : ℕ} [Fact l.Prime] (b c y : EllAdicAlgClosure l) (d : ℕ) (hd : 0 < d)
    (hc : ‖c‖ = 1) (hy : ‖y‖ ≤ 1) (h : (b ^ d) ^ 2 - c * y * b ^ d + c ^ 2 = 0) : ‖b‖ = 1 := by
  set β := b ^ d with hβ
  have hcy : ‖c * y * β‖ ≤ ‖β‖ := by
    rw [norm_mul, norm_mul, hc, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  have hβn : ‖β‖ = 1 := by
    rcases lt_trichotomy ‖β‖ 1 with hlt | heq | hgt
    · exfalso
      have h1 : ‖β ^ 2 - c * y * β‖ < ‖c ^ 2‖ := by
        rw [norm_pow c, hc, one_pow, sub_eq_add_neg]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_pow]; nlinarith [norm_nonneg β]
        · rw [norm_neg]; exact lt_of_le_of_lt hcy hlt
      apply add_ne_zero_of_norm_lt (c ^ 2) (β ^ 2 - c * y * β) h1
      linear_combination h
    · exact heq
    · exfalso
      have h1 : ‖c ^ 2 - c * y * β‖ < ‖β ^ 2‖ := by
        rw [norm_pow β, sub_eq_add_neg]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_pow, hc, one_pow]; nlinarith [norm_nonneg β]
        · rw [norm_neg]; nlinarith [norm_nonneg β]
      apply add_ne_zero_of_norm_lt (β ^ 2) (c ^ 2 - c * y * β) h1
      linear_combination h
  rw [hβ, norm_pow] at hβn
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg b) hd.ne').mp hβn

theorem norm_pow_sub_one_le_norm_sub_one {l : ℕ} [Fact l.Prime] (z : EllAdicAlgClosure l) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z ^ (k + 1) - 1 = z * (z ^ k - 1) + (z - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc ‖z‖ * ‖z ^ k - 1‖ ≤ 1 * ‖z ^ k - 1‖ := by gcongr
      _ ≤ ‖z - 1‖ := by rw [one_mul]; exact ih

theorem exists_norm_pow_sub_one_le_of_norm_eq_one {l : ℕ} [Fact l.Prime] (b : EllAdicAlgClosure l) (hb : ‖b‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ‖b ^ R - 1‖ ≤ δ := by
  obtain ⟨N, hN, h⟩ := exists_gt_forall_norm_pow_sub_one_le unitHasPowerNearOne_holds l {b} (by simpa using hb) δ hδ 0
  exact ⟨N, hN, h b (by simp)⟩

theorem norm_sq_sub_four_le_of_root_near_one {l : ℕ} [Fact l.Prime] (β y : EllAdicAlgClosure l) (δ : ℝ) (hδ : δ < 1)
    (hβ : ‖β - 1‖ ≤ δ) (h : β ^ 2 - y * β + 1 = 0) : ‖y ^ 2 - 4‖ ≤ δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hβ
  have hβn : ‖β‖ = 1 := by
    have e : β = 1 + (β - 1) := by ring
    have h1 : ‖β - 1‖ < ‖(1 : EllAdicAlgClosure l)‖ := by rw [norm_one]; linarith
    apply le_antisymm
    · rw [e]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by linarith))
    · by_contra hlt
      rw [not_le] at hlt
      have : ‖β + -(β - 1)‖ ≤ max ‖β‖ ‖β - 1‖ := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_; rw [norm_neg]
      have e3 : β + -(β - 1) = 1 := by ring
      rw [e3, norm_one] at this
      rcases le_max_iff.mp this with h2 | h2 <;> linarith
  have key : (y ^ 2 - 4) * β ^ 2 = (β - 1) ^ 2 * (β + 1) ^ 2 := by
    have hy : y * β = β ^ 2 + 1 := by linear_combination -h
    linear_combination (y * β + β ^ 2 + 1) * hy
  have hb1 : ‖β + 1‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hβn.le (by simp))
  have hn := congrArg norm key
  rw [norm_mul, norm_pow β, hβn, one_pow, mul_one, norm_mul, norm_pow, norm_pow] at hn
  rw [hn]
  calc ‖β - 1‖ ^ 2 * ‖β + 1‖ ^ 2 ≤ δ ^ 2 * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hb1
    _ ≤ δ := by nlinarith

theorem det_mul_self_sub_one_eq_zero_of_trace_sq_eq_four {F : Type} [CommRing F] (B : Matrix (Fin 2) (Fin 2) F) (hd : B.det = 1)
    (ht : B.trace ^ 2 = 4) : (B * B - 1).det = 0 := by
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at ht
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  linear_combination (B 0 0 * B 1 1 - B 0 1 * B 1 0 + 3) * hd - ht

end FunctionFieldLFunctionRoots
end G
end PadicSections
