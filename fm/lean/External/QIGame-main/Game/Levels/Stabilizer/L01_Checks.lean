import Game.Levels.TwoQubit

World "Stabilizer"
Level 1
Title "Two checks"

Introduction "
A stabilizer code is given by a set of *checks*: Pauli operators that commute with one
another, square to $1$, and never multiply to $-1$. The code space is the set of states
that every check leaves unchanged, $S\\psi = \\psi$: the common eigenspace with eigenvalue $+1$.

For three qubits take the checks $Z \\otimes Z \\otimes 1$ and $1 \\otimes Z \\otimes Z$. On a basis state $|abc\\rangle$ the first
gives $+1$ if qubits 1 and 2 agree and $-1$ if they differ; the second compares qubits 2
and 3.

Lean reads `A ⊗ B ⊗ C` as `(A ⊗ B) ⊗ C`. The mixed-product rule

`kron_mul : (A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`

holds for factors of any size, so you can use it once for the outer `⊗` and once more for
the inner one.
"

namespace QI

/-- The two checks of the three-qubit code commute. -/
Statement ZZI_comm_IZZ : (Z ⊗ Z ⊗ (1 : Op)) * ((1 : Op) ⊗ Z ⊗ Z) = ((1 : Op) ⊗ Z ⊗ Z) * (Z ⊗ Z ⊗ (1 : Op)) := by
  Hint "Each side needs the mixed-product rule twice."
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "Qubit by qubit, the two sides differ only by factors of `1`. Removing them is routine: use the tool of Two-Qubit World."
  tidy

end QI

Conclusion "Commuting checks have common eigenstates and can be measured together, in any order. Both sides became `Z ⊗ (Z * Z) ⊗ Z`; there was no need to simplify `Z * Z`."

open QI
