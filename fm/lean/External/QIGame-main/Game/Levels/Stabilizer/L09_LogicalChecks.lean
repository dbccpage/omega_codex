import Game.Levels.Stabilizer.L08_Recover

World "Stabilizer"
Level 8
Title "An operator on the code space"

Introduction "
How does one act on the stored qubit without leaving the code space? By `comm_fixed`, with
an operator that commutes with both checks. Flipping all three qubits, $X \\otimes X \\otimes X$, is a
candidate.

It meets the first check $Z \\otimes Z \\otimes 1$ on two qubits. Each gives a sign, and two signs
cancel. You compute this as in level 4.

For the second check $1 \\otimes Z \\otimes Z$ there is a shorter way. Lean reads `X ⊗ X ⊗ X` as
`(X ⊗ X) ⊗ X`, a pair of qubits and a single one, and `1 ⊗ Z ⊗ Z` as `(1 ⊗ Z) ⊗ Z`. On the
pair, $X \\otimes X$ and $1 \\otimes Z$ meet only on qubit 2 and so anticommute; on the third qubit, $X$
and $Z$ anticommute too. In Two-Qubit World you proved

`kron_anti_anti : A * B = -(B * A) → C * D = -(D * C) → (A ⊗ C) * (B ⊗ D) = (B ⊗ D) * (A ⊗ C)`

for factors of any size. Here `A = X ⊗ X` and `B = 1 ⊗ Z` act on the pair, and `C = X`,
`D = Z` on the third qubit. Mind the letters: in this rule `A` and `B` belong to the same
part of the system, not to the same operator as in `kron_mul`.
"

namespace QI

/-- $X \otimes X \otimes X$ commutes with both checks. -/
Statement XXX_comm :
    (X ⊗ X ⊗ X) * (Z ⊗ Z ⊗ (1 : Op)) = (Z ⊗ Z ⊗ (1 : Op)) * (X ⊗ X ⊗ X)
    ∧ (X ⊗ X ⊗ X) * ((1 : Op) ⊗ Z ⊗ Z) = ((1 : Op) ⊗ Z ⊗ Z) * (X ⊗ X ⊗ X) := by
  constructor
  rw [kron_mul, kron_mul, kron_mul, kron_mul]
  Hint "The left side has `X * Z` on the first two qubits. After `X_mul_Z` it contains `-(Z * X) ⊗ -(Z * X)`. Move both signs out of that tensor product, the left one first with `neg_kron` and then the right one with `kron_neg`. In the other order `neg_kron` would act on the outer tensor product."
  rw [X_mul_Z, neg_kron, kron_neg]
  tidy
  Hint "Second check. On the pair and on the single qubit the two operators anticommute, so the two signs cancel: that is `kron_anti_anti`. Apply it."
  Hint (hidden := true) "Type `apply kron_anti_anti`."
  apply kron_anti_anti
  rw [kron_mul, kron_mul, X_mul_Z, kron_neg]
  tidy
  exact X_mul_Z

end QI

Conclusion "$X \\otimes X \\otimes X$ commutes with both checks. By `comm_fixed` it maps code states to code states. Two tensor products of $1$, $X$ and $Z$ commute when the number of qubits on which one has `X` and the other `Z` is even, and anticommute when it is odd."

open QI
