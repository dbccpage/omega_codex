import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixPowers
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

def AxDegreeConstant (l d : ℕ) : ℝ := (l : ℝ) ^ ((4 : ℝ) - 4 / (l : ℝ) ^ (Nat.log l d))

variable {l : ℕ} [Fact l.Prime]

theorem four_div_pow_le_four (k : ℕ) : (4 : ℝ) / (l : ℝ) ^ k ≤ 4 :=
  div_le_self (by norm_num) (one_le_pow₀ (one_le_cast_prime (l := l)))

theorem one_le_axDegreeConstant (d : ℕ) : 1 ≤ AxDegreeConstant l d :=
  Real.one_le_rpow (one_le_cast_prime (l := l)) (by linarith [four_div_pow_le_four (l := l) (Nat.log l d)])

theorem axDegreeConstant_le_pow_four (d : ℕ) : AxDegreeConstant l d ≤ (l : ℝ) ^ (4 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_cast_prime (l := l))
    (by have : (0 : ℝ) ≤ 4 / (l : ℝ) ^ (Nat.log l d) := by positivity
        linarith)

theorem axDegreeConstant_mono {d d' : ℕ} (h : d' ≤ d) : AxDegreeConstant l d' ≤ AxDegreeConstant l d := by
  have hl1 := one_le_cast_prime (l := l)
  refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
  have hk : (l : ℝ) ^ (Nat.log l d') ≤ (l : ℝ) ^ (Nat.log l d) := pow_le_pow_right₀ hl1 (Nat.log_mono_right h)
  have : (4 : ℝ) / (l : ℝ) ^ (Nat.log l d) ≤ 4 / (l : ℝ) ^ (Nat.log l d') :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hk
  linarith

theorem rpow_mul_axDegreeConstant_le (f d' : ℕ) (hd' : d' < l ^ (f + 1)) :
    (l : ℝ) ^ (((l ^ (f + 1) - l ^ f : ℕ) : ℝ))⁻¹ * AxDegreeConstant l d' ≤ AxDegreeConstant l (l ^ (f + 1)) := by
  have hl := prime_cast_real_pos (l := l)
  have hl1 := one_le_cast_prime (l := l)
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hlog : Nat.log l d' ≤ f := by
    rcases Nat.eq_zero_or_pos d' with rfl | hpos
    · simp
    · have := Nat.log_lt_of_lt_pow hpos.ne' hd'; omega
  unfold AxDegreeConstant
  rw [← Real.rpow_add hl, Nat.log_pow (Fact.out : l.Prime).one_lt]
  refine Real.rpow_le_rpow_of_exponent_le hl1 ?_
  have hm : (((l ^ (f + 1) - l ^ f : ℕ) : ℝ)) = (l : ℝ) ^ f * ((l : ℝ) - 1) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega))]
    push_cast; ring
  rw [hm]
  have ht : (0 : ℝ) < (l : ℝ) ^ f := by positivity
  have hk : (4 : ℝ) / (l : ℝ) ^ f ≤ 4 / (l : ℝ) ^ (Nat.log l d') :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hl1 hlog)
  have key : ((l : ℝ) ^ f * ((l : ℝ) - 1))⁻¹ ≤ 4 / (l : ℝ) ^ f - 4 / (l : ℝ) ^ (f + 1) := by
    rw [pow_succ]
    have hl0 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ ht.ne' (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (l : ℝ) ≤ 4 * ((l : ℝ) - 1) ^ 2 := by nlinarith
    have ht2 : (0 : ℝ) < (l : ℝ) ^ f * (l : ℝ) ^ f := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 ht2.le]
  linarith

end PadicSections.G.SectionDatumSenTheory
