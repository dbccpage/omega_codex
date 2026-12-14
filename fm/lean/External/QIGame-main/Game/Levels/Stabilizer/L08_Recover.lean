import Game.Levels.Stabilizer.L07_Syndrome

World "Stabilizer"
Level 7
Title "Undoing the error"

Introduction "
If at most one bit flip occurred, the syndrome $(-1, +1)$ says that the first qubit was
flipped. The correction is to flip it again. This restores every state of the three
qubits, whether it is a code state or not, because $X^2 = 1$.

You need `mulVec_mulVec : A *ᵥ (B *ᵥ ψ) = (A * B) *ᵥ ψ` from Logic World and
`one_kron_one : 1 ⊗ 1 = 1` from Two-Qubit World, which holds for identities of any size.
"

namespace QI

/-- Flipping the first qubit twice restores the state. -/
Statement recover (ψ : Vec (2 * 2 * 2)) :
    (X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ((X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ) = ψ := by
  rw [mulVec_mulVec, kron_mul, kron_mul, X_sq]
  tidy
  rw [one_kron_one, one_kron_one]
  tidy

end QI

Conclusion "Measure the checks, read the syndrome, apply the matching flip: when at most one bit flip has occurred, that is one round of error correction. Level 6 needed $\\psi$ to be a code state, so that the checks locate the flip; the repair itself works on every state, because $X \\otimes 1 \\otimes 1$ is its own inverse."

open QI
