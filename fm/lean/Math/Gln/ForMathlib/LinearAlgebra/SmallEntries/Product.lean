import Gln.ForMathlib.LinearAlgebra.SmallEntries.Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

theorem natAbs_mul_apply_le {m n : Type*} {A : Matrix m ι ℤ} {B : Matrix ι n ℤ} {a b : ℕ}
    (hA : ∀ i k, (A i k).natAbs ≤ a) (hB : ∀ k j, (B k j).natAbs ≤ b) (i : m) (j : n) :
    ((A * B) i j).natAbs ≤ Fintype.card ι * a * b := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc]
  exact Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (hA i k) (hB k j))

namespace GeneralLinearGroup

instance countable {n : ℕ} : Countable (GL (Fin n) ℤ) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  Units.val_injective.countable

end GeneralLinearGroup

end Matrix
