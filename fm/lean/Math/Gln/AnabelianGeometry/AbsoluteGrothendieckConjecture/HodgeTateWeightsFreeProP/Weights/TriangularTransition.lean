import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open Matrix

theorem transition_mul_eq_one_mod_submodule {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : Submodule K M) {d d' : ℕ} (x : Fin d → M) (y : Fin d' → M)
    (C : Matrix (Fin d') (Fin d) K) (D : Matrix (Fin d) (Fin d') K)
    (hind : ∀ c : Fin d → K, ∑ i, c i • x i ∈ B → c = 0)
    (hy : ∀ j, y j - ∑ l, C j l • x l ∈ B) (hx : ∀ i, x i - ∑ j, D i j • y j ∈ B) :
    D * C = 1 := by
  ext i l
  have hmem : ∑ l, ((1 : Matrix (Fin d) (Fin d) K) i l - (D * C) i l) • x l ∈ B := by
    have heq : ∑ l, ((1 : Matrix (Fin d) (Fin d) K) i l - (D * C) i l) • x l =
        (x i - ∑ j, D i j • y j) + ∑ j, D i j • (y j - ∑ l, C j l • x l) := by
      simp only [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mul_apply,
        Finset.sum_smul, smul_sub, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm (f := fun l j => (D i j * C j l) • x l)]
      abel
    rw [heq]
    exact B.add_mem (hx i) (B.sum_mem fun j _ => B.smul_mem _ (hy j))
  have := congrFun (hind _ hmem) l
  exact (sub_eq_zero.1 this).symm

theorem sum_weights_eq_of_block_transition {K : Type} [Field K] (f : ℤ → K) {d d' : ℕ} (k : Fin d → ℤ)
    (k' : Fin d' → ℤ) (C : Matrix (Fin d') (Fin d) K) (D : Matrix (Fin d) (Fin d') K)
    (hDC : D * C = 1) (hCD : C * D = 1) (hblock : ∀ j l, C j l ≠ 0 → k l = k' j) :
    ∑ i, f (k i) = ∑ j, f (k' j) := by
  set Q : Matrix (Fin d) (Fin d) K := diagonal fun i => f (k i)
  set Q' : Matrix (Fin d') (Fin d') K := diagonal fun j => f (k' j)
  have hQC : Q' * C = C * Q := by
    ext j l
    rw [diagonal_mul, mul_diagonal]
    by_cases h : C j l = 0
    · rw [h, mul_zero, zero_mul]
    · rw [hblock j l h, mul_comm]
  have h1 : Matrix.trace Q = ∑ i, f (k i) := trace_diagonal _
  have h2 : Matrix.trace Q' = ∑ j, f (k' j) := trace_diagonal _
  rw [← h1, ← h2]
  calc Matrix.trace Q = Matrix.trace (Q * (D * C)) := by rw [hDC, Matrix.mul_one]
    _ = Matrix.trace (C * (Q * D)) := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace ((Q' * C) * D) := by rw [hQC, Matrix.mul_assoc]
    _ = Matrix.trace Q' := by rw [Matrix.mul_assoc, hCD, Matrix.mul_one]

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
