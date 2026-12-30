import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open PowerSeries

theorem eq_zero_of_derivative_eq_mulVec_of_constantCoeff {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (PowerSeries K)) (V : Fin m → PowerSeries K)
    (hV : ∀ i, CompatibilityTheory.PowerSeries.derivative K (V i) = A.mulVec V i) (h0 : ∀ i, constantCoeff (V i) = 0) : V = 0 := by
  have key : ∀ k, ∀ i, coeff k (V i) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i
      cases k with
      | zero => simpa using h0 i
      | succ k =>
        have h1 := congrArg (coeff k) (hV i)
        rw [coeff_derivative] at h1
        have h2 : coeff k (A.mulVec V i) = 0 := by
          simp only [Matrix.mulVec, dotProduct, map_sum]
          refine Finset.sum_eq_zero fun l _ => ?_
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hq2 : q.2 ≤ k := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
            omega
          rw [ih q.2 (by omega) l, mul_zero]
        rw [h2] at h1
        have hk : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        exact (mul_eq_zero.1 h1).resolve_right hk
  funext i
  ext k
  simpa using key k i

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
