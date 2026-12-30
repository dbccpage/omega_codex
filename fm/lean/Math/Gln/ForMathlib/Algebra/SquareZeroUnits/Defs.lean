import Mathlib

namespace Science.SquareZeroUnits

def squareZeroGroup (R : Type*) [Ring R] : Subgroup Rˣ :=
  Subgroup.closure {u : Rˣ | ((u : R) - 1) * ((u : R) - 1) = 0}

def oneAdd {R : Type*} [Ring R] (n : R) (h : n * n = 0) : Rˣ where
  val := 1 + n
  inv := 1 - n
  val_inv := by simp [mul_sub, add_mul, h]
  inv_val := by simp [sub_mul, mul_add, h]

def clearedBy {R : Type*} [Ring R] (Λ : Subring R) (M : Submonoid ℕ) : Subring R where
  carrier := {x | ∃ m ∈ M, m • x ∈ Λ}
  mul_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    have := Λ.mul_mem hx hy
    rwa [smul_mul_smul_comm] at this
  one_mem' := ⟨1, M.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, M.mul_mem hm hn, ?_⟩
    rw [smul_add]
    refine Λ.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact nsmul_mem hx n
    · rw [mul_smul]; exact nsmul_mem hy m
  zero_mem' := ⟨1, M.one_mem, by simp⟩
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [smul_neg]; exact Λ.neg_mem hx⟩

def primeTo (p : ℕ) : Submonoid ℕ where
  carrier := {m | Nat.Coprime p m}
  mul_mem' := fun h k => Nat.Coprime.mul_right h k
  one_mem' := by simp

end Science.SquareZeroUnits
