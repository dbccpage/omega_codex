import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.UnramifiedCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricRoots

open Complex Finset
open QuaternionForms QuaternionForms.WeilReal
open Polynomial.Chebyshev (S S_add_two)
open FiniteCoverTheory (HasShifts)
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Cheb

theorem step (m : ℕ) (x : ℂ) : (S ℂ (m + 2 : ℕ)).eval x = x * (S ℂ (m + 1 : ℕ)).eval x - (S ℂ m).eval x := by
  push_cast; rw [S_add_two]; simp

theorem pair {x y : ℂ} (h : x * y = 1) (m : ℕ) : (S ℂ m).eval (x + y) = ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i) := by
  have k (m : ℕ) : (S ℂ (m + 1 : ℕ)).eval (x + y) = y * (S ℂ m).eval (x + y) + x ^ (m + 1) := by
    induction m with
    | zero => simp [add_comm]
    | succ m a => rw [step, a]; linear_combination (S ℂ m).eval (x + y) * h
  induction m with
  | zero => simp
  | succ m a =>
    rw [k, a, sum_range_succ _ (m + 1), mul_sum, Nat.sub_self, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun i m' => by rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 m')), pow_succ]; ring

theorem fold {x y : ℂ} (h : x * y = 1) (m : ℕ) : (S ℂ m).eval (x + y) = ∑ j ∈ range ((m + 1) / 2), (x ^ (m - 2 * j) + y ^ (m - 2 * j)) + if 2 ∣ m then 1 else 0 := by
  have k (m : ℕ) : (S ℂ (m + 2 : ℕ)).eval (x + y) = (S ℂ m).eval (x + y) + (x ^ (m + 2) + y ^ (m + 2)) := by
    rw [pair h, pair h, sum_range_succ, sum_range_succ', add_assoc, add_comm (x ^ (m + 2))]
    congr 1
    · refine sum_congr rfl fun i m' => ?_
      rw [show m + 2 - (i + 1) = m - i + 1 by have := mem_range.1 m'; omega]
      linear_combination x ^ i * y ^ (m - i) * h
    · simp
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m a _ =>
    rw [k, a, show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega, sum_range_succ']
    simp only [show ∀ j, m + 2 - 2 * (j + 1) = m - 2 * j by omega, Nat.dvd_add_self_right, mul_zero, Nat.sub_zero]
    ring

theorem at_zero (m : ℕ) : (S ℂ m).eval 0 = if 2 ∣ m then (-1) ^ (m / 2) else 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m a _ => rw [step, a, show (m + 2) / 2 = m / 2 + 1 by omega]; simp only [Nat.dvd_add_self_right]; split_ifs <;> simp [pow_succ]

theorem spin {v : ℂ} (h : v ^ 2 = 1) (c : GaussianFoundations.Lie.S3) (m : ℕ) : (S ℂ m).eval (v * spinChar 1 c) = v ^ m * spinChar m c := by
  induction m using Nat.twoStepInduction with
  | zero => simp [spinChar_zero]
  | one => simp
  | more m a b => rw [step, a, b, spinChar_add_two, spinChar_one]; push_cast; linear_combination v ^ m * spinChar m c * h

theorem hs_sum (n : ℕ) (f : ℕ → WeilReal → ℂ) (μ : ℕ → Multiset ℂ) (h : ∀ j < n, HasShifts (f j) (μ j)) :
    HasShifts (fun w => ∑ j ∈ range n, f j w) ((Multiset.range n).bind μ) := by
  induction n with
  | zero => exact .zero
  | succ n a =>
    simp only [sum_range_succ, Multiset.range_succ, Multiset.cons_bind, add_comm (μ n)]
    exact (a fun j l => h j (by omega)).add (h n (by omega))

def sg (w : WeilReal) : ℂ := if phase w = 0 then -1 else 1
theorem sign_sq_eq_one (w) : sg w ^ 2 = 1 := by unfold sg; split_ifs <;> simp
theorem hs_line (e : ℕ) (t : ℝ) : HasShifts (fun w => exp (t * pos w * I) * sg w ^ e) {((e % 2 : ℕ) : ℂ) - t * I} := by
  simp only [pow_eq_pow_mod e (sign_sq_eq_one _)]
  rcases Nat.mod_two_eq_zero_or_one e with h | h <;> rw [h]
  · simpa using HasShifts.one t
  · simpa [sg] using HasShifts.sign t

theorem maass (e m : ℕ) (t : ℝ) : HasShifts (fun w => ∑ j ∈ range (m + 1), (sg w ^ e * exp (t * pos w * I)) ^ j * (sg w ^ e * exp (-(t * pos w * I))) ^ (m - j))
    ((ArchimedeanType.maass t).shifts e m) := by
  rw [ArchimedeanType.shifts, ← Multiset.bind_singleton]
  refine hs_sum _ _ _ fun j l => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 l)
  convert hs_line (e * (j + k)) ((j - k) * t) using 2 with w
  · rw [Nat.add_sub_cancel_left, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_mul_mul_comm, ← exp_add, ← pow_add, ← pow_mul, mul_comm]
    congr 2; push_cast; ring
  · push_cast; ring

theorem hol (e m : ℕ) {n : ℕ} (n0 : 0 < n) : HasShifts (fun w => ∑ j ∈ range ((m + 1) / 2), ((phase w ^ n) ^ (m - 2 * j) + conj (phase w ^ n) ^ (m - 2 * j)) +
    if 2 ∣ m then sg w ^ (m / 2) else 0) ((ArchimedeanType.hol n).shifts e m) := by
  refine .add (hs_sum _ _ _ fun j l => ?_) ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show 2 * j < m by omega)
    convert HasShifts.induced 0 (Nat.mul_pos n0 k.succ_pos) using 2 with w
    · rw [show 2 * j + k + 1 - 2 * j = k + 1 by omega, ← map_pow, add_conj, pow_mul]; simp
    · push_cast; ring
    · congr 1; push_cast; ring
  · split_ifs
    · simpa using hs_line (m / 2) 0
    · exact .zero

theorem phase_norm {w : WeilReal} (h : phase w ≠ 0) : phase w * conj (phase w) = 1 := by
  have n : (‖w.1.1‖ : ℂ) ≠ 0 := by simp
  rcases w.2 with ⟨a, b⟩ | ⟨a, b⟩
  · have := Quaternion.normSq_def' w.1.1
    rw [Quaternion.normSq_eq_norm_mul_self, a, b] at this
    have := congrArg ofReal this
    push_cast at this
    simp only [phase, map_div₀, map_add, map_mul, conj_ofReal, conj_I]
    field_simp
    linear_combination -this - (w.1.1.imI : ℂ) ^ 2 * I_mul_I
  · simp [phase, a, b] at h

theorem shifts {κ : ArchimedeanType} (k : κ ≠ .hol 0) {e : ℕ} {F : WeilReal → ℂ} (h : HasShifts F (κ.shifts e 1)) (m : ℕ) : HasShifts (fun w => (S ℂ m).eval (F w)) (κ.shifts e m) := by
  rcases κ with n | t
  · have n0 : 0 < n := Nat.pos_of_ne_zero fun z => k (by rw [z])
    convert hol e m n0 using 2 with w
    rw [h.unique (hol e 1 n0)]
    by_cases z : phase w = 0
    · rw [sum_eq_zero fun j l => by simp [z, n0.ne', show m - 2 * j ≠ 0 by have := mem_range.1 l; omega]]
      simp [z, n0.ne', at_zero, sg]
    · simpa [sg, z] using fold (x := phase w ^ n) (y := conj (phase w ^ n)) (by rw [map_pow, ← mul_pow, phase_norm z, one_pow]) m
  · convert maass e m t using 2 with w
    rw [h.unique (maass e 1 t), ← pair]
    · simp [sum_range_succ, add_comm]
    · rw [mul_mul_mul_comm, ← exp_add, ← mul_pow, ← sq, sign_sq_eq_one]; simp

end GeneralLinearForms.ClassicalNewforms.Cheb
