import Computation.CountDerivLowerBounds

namespace ComputationReview.EqualityReadouts

open OmegaCodex.Computation.CountDerivLowerBounds

def difference {n : Nat} (x y : Fin n) : Int := (x.val : Int) - (y.val : Int)

/-- Two separated factors suffice to compute the signed difference of two labels. -/
theorem difference_two_factors (n : Nat) : HasFactorRank (@difference n) 2 := by
  refine ⟨fun i x => if i.val = 0 then (x.val : Int) else 1,
          fun i y => if i.val = 0 then 1 else -(y.val : Int), ?_⟩
  intro x y
  simp [finSum, difference, Int.sub_eq_add_neg]

theorem difference_zero_iff {n : Nat} (x y : Fin n) : difference x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold difference at h
    apply Fin.ext
    omega
  · rintro rfl
    simp [difference]

/-- Requiring the exact indicator after the zero test changes the factor budget. -/
theorem zero_test_changes_factor_budget (n : Nat) (hn : 2 < n) :
    HasFactorRank (@difference n) 2 ∧
    (∀ x y : Fin n, difference x y = 0 ↔ x = y) ∧
    ¬ HasFactorRank (fun x y : Fin n => if x = y then (1 : Int) else 0) 2 := by
  refine ⟨difference_two_factors n, difference_zero_iff, ?_⟩
  intro h
  exact (Nat.not_le_of_gt hn) (identity_factor_rank_ge n 2 h)

/-- Read the low bits of a count after introducing r unrestricted binary variables. -/
def scaledResidue (r bits count : Nat) : Nat := (2^r * count) % 2^bits

theorem scaled_count_precision (n r bits : Nat) :
    (∀ x y, x ≤ 2^n → y ≤ 2^n → scaledResidue r bits x = scaledResidue r bits y → x = y)
      ↔ r + n < bits := by
  constructor
  · intro injective
    by_cases enough : r + n < bits
    · exact enough
    · have divides := Nat.pow_dvd_pow 2 (show bits ≤ r + n by omega)
      have erased : scaledResidue r bits (2^n) = scaledResidue r bits 0 := by
        simp [scaledResidue, ← Nat.pow_add, Nat.mod_eq_zero_of_dvd divides]
      have impossible := injective _ _ (Nat.le_refl _) (Nat.zero_le _) erased
      have positive := Nat.two_pow_pos n
      omega
  · intro enough x y hx hy same
    have bound (z : Nat) (hz : z ≤ 2^n) : 2^r * z < 2^bits :=
      calc
        2^r * z ≤ 2^r * 2^n := Nat.mul_le_mul_left _ hz
        _ = 2^(r+n) := (Nat.pow_add ..).symm
        _ < 2^(r+n+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos (r+n); omega
        _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) enough
    simp only [scaledResidue, Nat.mod_eq_of_lt (bound x hx), Nat.mod_eq_of_lt (bound y hy)] at same
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) same

end ComputationReview.EqualityReadouts
