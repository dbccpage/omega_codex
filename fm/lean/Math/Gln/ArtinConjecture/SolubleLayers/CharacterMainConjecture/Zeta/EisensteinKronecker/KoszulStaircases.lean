import Mathlib

namespace ArtinSoluble.C.Zeta
variable {ι C : Type*} [AddCommGroup C]

def kos (T : ι → C → C) (c : List ι → C) : List ι → C
  | [] => 0
  | g :: s => T g (c s) - kos T (fun t => c (g :: t)) s

def IsKoszulStaircase (d : C → C) (T : ι → C → C) (A B : ℕ → AddSubgroup C) (u : List ι) (e : List ι → C) : Prop :=
  ∀ J, J.Sublist u → e J ∈ B (u.length - J.length) ∧ d (e J) - kos T e J ∈ A (u.length - J.length + 1)

def rat (A : AddSubgroup C) : AddSubgroup C where
  carrier := {c | ∃ m : ℕ, m ≠ 0 ∧ m • c ∈ A}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := fun ⟨m, a, b⟩ ⟨l, c, d⟩ => ⟨m * l, mul_ne_zero a c, by
    rw [smul_add, mul_nsmul, mul_nsmul']; exact add_mem (nsmul_mem b l) (nsmul_mem d m)⟩
  neg_mem' := fun ⟨m, a, b⟩ => ⟨m, a, by simpa using b⟩

end ArtinSoluble.C.Zeta
