import Gln.ForMathlib.LinearAlgebra.Nilpotent.MatrixExponential
import Gln.ForMathlib.LinearAlgebra.Nilpotent.Basic

namespace Finset

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

theorem sum_range_sum_antidiagonal (F : ℕ → ℕ → M) (vanish : ∀ i j, n ≤ i + j → F i j = 0) :
    ∑ k ∈ range n, ∑ p ∈ HasAntidiagonal.antidiagonal k, F p.1 p.2 =
      ∑ i ∈ range n, ∑ j ∈ range n, F i j := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ F, sum_range_diag_flip]
  exact sum_congr rfl fun i _ ↦ sum_subset (by simp) fun j _ hj ↦ vanish i j (by grind)

theorem sum_inverse_factorial_smul_sum_choose (unit : IsUnit ((2 * n).factorial : R))
    (F : ℕ → ℕ → M) (vanish : ∀ i j, n ≤ i ∨ n ≤ j → F i j = 0) :
    ∑ k ∈ range (2 * n), Ring.inverse (k.factorial : R) •
        ∑ p ∈ HasAntidiagonal.antidiagonal k, k.choose p.1 • F p.1 p.2 =
      ∑ i ∈ range (2 * n), ∑ j ∈ range (2 * n),
        (Ring.inverse (i.factorial : R) * Ring.inverse (j.factorial : R)) • F i j := by
  rw [← sum_range_sum_antidiagonal _ fun i j le ↦ by rw [vanish i j (by omega), smul_zero]]
  simp only [smul_sum]
  refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
  have unit_k := unit.natCast_factorial_of_le (mem_range.1 hk).le
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.castChoose_eq unit_k hp, mul_assoc,
    Ring.inverse_mul_cancel_left _ _ unit_k]

end Finset

theorem IsNilpotent.normedSpace_exp_eq {A : Type*} [Ring A] [Algebra ℚ A] [TopologicalSpace A]
    [IsTopologicalRing A] {a : A} (ha : IsNilpotent a) :
    NormedSpace.exp a = IsNilpotent.exp a := by
  obtain ⟨k, hk⟩ := ha
  rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_sum_range_of_pow_eq_zero ℚ hk]

namespace Matrix

theorem exp_mul_eq_mul_exp_of_isNilpotent {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] [Algebra ℚ R] {A : Matrix ι ι R} {B : Matrix κ κ R}
    {X : Matrix ι κ R} (hA : IsNilpotent A) (hB : IsNilpotent B) (intertwines : A * X = X * B) :
    IsNilpotent.exp A * X = X * IsNilpotent.exp B := by
  rw [← toLin'.injective.eq_iff, toLin'_mul, toLin'_mul] at intertwines ⊢
  have operators := Module.End.commute_exp_left_of_commute (hB.map toLinAlgEquiv')
    (hA.map toLinAlgEquiv') intertwines
  rwa [← hA.map_exp, ← hB.map_exp] at operators

end Matrix
