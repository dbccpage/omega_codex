import Game.Levels.Stabilizer.L06_CommFixed

World "Stabilizer"
Level 6
Title "The syndrome"

Introduction "
Now put the pieces together. Take any code state $\\psi$, that is, any state fixed by both
checks, and flip its first qubit. What do the checks give on the damaged state?

First introduce `ψ` and the two assumptions with `intro`. What remains is an \"and\", which
`constructor` splits. For its first half apply `syndrome`, for its second
`comm_fixed`. Each leaves two premises to prove: the (anti)commutation relation, which
you proved in level 4 as `ZZI_anti_X1` and `IZZ_comm_X1`, and the fact that $\\psi$ is
fixed, which is an assumption.
"

namespace QI

/-- After a bit flip on the first qubit of a code state, the checks give $-1$ and $+1$. -/
Statement syndrome_X1 : ∀ ψ : Vec (2 * 2 * 2),
    (Z ⊗ Z ⊗ (1 : Op)) *ᵥ ψ = ψ → ((1 : Op) ⊗ Z ⊗ Z) *ᵥ ψ = ψ →
    (Z ⊗ Z ⊗ (1 : Op)) *ᵥ ((X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ) = -((X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ)
    ∧ ((1 : Op) ⊗ Z ⊗ Z) *ᵥ ((X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ) = (X ⊗ (1 : Op) ⊗ (1 : Op)) *ᵥ ψ := by
  intro ψ h1 h2
  constructor
  Hint "The first check anticommutes with the error, so the theorem `syndrome` of Logic World gives the sign. Apply it."
  Hint (hidden := true) "Type `apply syndrome`."
  apply syndrome
  Hint (hidden := true) "Lean asks for the anticommutation relation of the first check with the error. You proved it in level 4. Type `exact ZZI_anti_X1`."
  exact ZZI_anti_X1
  exact h1
  Hint "The second check commutes with the error. That is the case of the last level, `comm_fixed`."
  Hint (hidden := true) "Type `apply comm_fixed`."
  apply comm_fixed
  Hint (hidden := true) "The commutation relation of the second check with the error is `IZZ_comm_X1`, from level 4. Type `exact IZZ_comm_X1`."
  exact IZZ_comm_X1
  exact h2

end QI

Conclusion "
The pair of signs $(-1, +1)$ is the *syndrome* of a flip on the first qubit. It is the same
for every code state: it does not depend on $a$ and $b$ in $a|000\\rangle + b|111\\rangle$, so measuring
the checks reveals the error and nothing about the stored qubit.

In the same way a flip on the second qubit gives $(-1, -1)$, a flip on the third $(+1, -1)$,
and no error $(+1, +1)$. If only bit flips occur, and at most one, the syndrome says where, and
applying the same flip again repairs the state: that is the next level. (That a measurement on an eigenstate gives the eigenvalue with certainty and leaves the
state as it is, is the measurement postulate, which this game states in words only.)
"

NewTheorem QI.ZZI_anti_X1 QI.IZZ_comm_X1 QI.comm_fixed

open QI
