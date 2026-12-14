import Game.Levels.TwoQubit.L09_BellXX

World "TwoQubit"
Level 9
Title "An operator crosses the Bell pair"

Introduction "
The closing level of this world. Two parties share the Bell state, one qubit each. If the
first flips their qubit, the state of the pair is the same as if the second had flipped
theirs: $X \\otimes 1$ and $1 \\otimes X$ do the same to $|\\Phi\\rangle$.

No new computation with kets is needed. The previous level says that flipping both qubits
does nothing, and $X^2 = 1$. So flip both, and then the first once more.
"

namespace QI

/-- A bit flip on one half of the Bell state equals a bit flip on the other half. -/
Statement slide_X : (X ⊗ 1) *ᵥ Phi = (1 ⊗ X) *ᵥ Phi := by
  Hint (strict := true) (hidden := true) "State as `h` that flipping both qubits and then the first one again does the same to `Phi` as flipping the second."
  have h : (X ⊗ 1) *ᵥ ((X ⊗ X) *ᵥ Phi) = (1 ⊗ X) *ᵥ Phi
  rw [mulVec_mulVec, kron_mul, X_sq]
  tidy
  Hint (hidden := true) "The previous level simplifies a part of `h`."
  rw [XX_Phi] at h
  exact h

end QI

Conclusion "
For a general operator the rule is $(A \\otimes 1)|\\Phi\\rangle = (1 \\otimes A^T)|\\Phi\\rangle$, with the transpose of $A$;
for $X$ the transpose changes nothing. So what one party does to their half can be
described as done to the other half, and if $A$ is a unitary gate the other party can undo its
action on the pair by applying the inverse of $A^T$.
Teleportation and dense coding rest on this; Quantum Circuit World ends with an example.

The Bell state is also unchanged by $Z \\otimes Z$, which commutes with $X \\otimes X$ by level 5. A
state fixed by every member of a set of commuting Pauli strings is said to be stabilized
by them, and when the set singles out one state up to a factor, as these two do, it is
called a stabilizer state. The Bell state is the smallest entangled one. Measurement World checks
the claim about $Z \\otimes Z$.
"

NewTheorem QI.XX_Phi

-- The game checks the player's lines after the end of this file; opening the namespace
-- here makes the symbols of the game available to type.
open QI
