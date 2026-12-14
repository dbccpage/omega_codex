import Game.Levels.Logic.L09_Define

World "Logic"
Level 10
Title "An error flips the eigenvalue"

Introduction "
A state $\\psi$ is stabilized by $S$ when $S\\psi = \\psi$. Suppose an error $F$ acts on it. If
$F$ anticommutes with $S$, the damaged vector $F\\psi$ satisfies the eigenvalue equation of $S$ for $-1$:
when it is not zero, it is an eigenstate with that eigenvalue.

In a stabilizer code $S$ is a Pauli operator with $S^2 = 1$, $\\psi$ is a normalised code
state and $F$ a Pauli error. Then $F\\psi$ is not zero, and measuring $S$ gives $-1$ with
certainty and leaves the state as it is. The measurement detects that an error flipped
this eigenvalue; telling which error it was needs further stabilizers.

The statement contains two \"for all\" and two \"if … then\". `intro` can take several
names at once: `intro S F`. Here $n$ is the size of the matrices, $2^q$ for $q$ qubits,
and `ψ : Vec n` is a vector with $n$ components, as `S : Mat n` is an $n \\times n$ matrix. The
state of one qubit, `Ket`, is `Vec 2`.
You need one more rule:

`neg_mulVec : (-A) *ᵥ ψ = -(A *ᵥ ψ)`
"

namespace QI

/-- If the error $F$ anticommutes with $S$ and $S\psi = \psi$, then $S(F\psi) = -F\psi$. -/
Statement syndrome {n : Nat} : ∀ S F : Mat n, S * F = -(F * S) → ∀ ψ : Vec n, S *ᵥ ψ = ψ → S *ᵥ (F *ᵥ ψ) = -(F *ᵥ ψ) := by
  Hint (hidden := true) "Bring the operators, the state and the two assumptions in front of the final equation above the line with `intro`, one name for each."
  intro S F
  intro hF
  intro ψ hS
  Hint (hidden := true) "Combine the two operators into one, so that `{hF}` can act on them."
  rw [mulVec_mulVec, hF]
  Hint (hidden := true) "Pull the sign out of the action, then separate the two operators again: `mulVec_mulVec` read from right to left."
  rw [neg_mulVec, ← mulVec_mulVec]
  rw [hS]

end QI

Conclusion "
You have proved the algebraic core of error detection. The proof never asked what $S$,
$F$ or $\\psi$ are: it holds for any number of qubits.

You now know the logical moves of Lean. Two-Qubit World is next.
"

NewDefinition QI.invXZ
NewTheorem QI.neg_mulVec

open QI
