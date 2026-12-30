import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.IntegerInverseBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section LtL_N3_Bsec
variable {K : Type} [NormedCommRing K]

theorem inverse_mul_one_add_pow_sub_one_eq_sum_choose (M : ℕ) (hU : IsUnit ((M + 1 : ℕ) : K)) (hk : ∀ k : ℕ, IsUnit ((k + 1 : ℕ) : K)) (x : K) :
    Ring.inverse ((M + 1 : ℕ) : K) * ((1 + x) ^ (M + 1) - 1)
      = ∑ k ∈ Finset.range (M + 1), ((M.choose k : ℕ) : K) * (Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1)) := by
  have e1 : (1 + x) ^ (M + 1) - 1 = ∑ k ∈ Finset.range (M + 1), x ^ (k + 1) * (((M + 1).choose (k + 1) : ℕ) : K) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp
  rw [e1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have e2 : ((M + 1 : ℕ) : K) * ((M.choose k : ℕ) : K) = (((M + 1).choose (k + 1) : ℕ) : K) * ((k + 1 : ℕ) : K) := by
    have := congrArg (Nat.cast (R := K)) (Nat.add_one_mul_choose_eq M k)
    push_cast at this ⊢; exact this
  have e3 : (((M + 1).choose (k + 1) : ℕ) : K) = ((M + 1 : ℕ) : K) * ((M.choose k : ℕ) : K) * Ring.inverse ((k + 1 : ℕ) : K) := by
    rw [e2, mul_assoc, Ring.mul_inverse_cancel _ (hk k), mul_one]
  rw [e3]
  calc Ring.inverse ((M + 1 : ℕ) : K) * (x ^ (k + 1) * (((M + 1 : ℕ) : K) * ((M.choose k : ℕ) : K) * Ring.inverse ((k + 1 : ℕ) : K)))
      = (Ring.inverse ((M + 1 : ℕ) : K) * ((M + 1 : ℕ) : K)) * (((M.choose k : ℕ) : K) * (Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1))) := by ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ hU, one_mul]

variable [IsUltrametricDist K] {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

omit [IsUltrametricDist K] hp in
theorem norm_prime_pow_mul (n : ℕ) (w : K) : ‖(((l ^ n : ℕ)) : K) * w‖ = ‖w‖ / (l : ℝ) ^ n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have : (((l ^ (n + 1) : ℕ)) : K) * w = (l : K) * ((((l ^ n : ℕ)) : K) * w) := by push_cast; ring
    rw [this, hl, ih, pow_succ]; field_simp

theorem norm_logarithm_term_le [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (k : ℕ) (x : K) :
    ‖Ring.inverse ((k + 1 : ℕ) : K) * x ^ (k + 1)‖ ≤ (k + 1) * ‖x‖ ^ (k + 1) := by
  have := (isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI (k + 1) (by omega)).2 (x ^ (k + 1))
  refine this.trans ?_
  push_cast
  gcongr
  exact norm_pow_le' _ (by omega)
end LtL_N3_Bsec
end PadicSections.G.LocalCurveModels
