import Game.Levels.ManyQubit.L09_FlipAll

World "ManyQubit"
Level 9
Title "The logical X of a chain of any length"

Introduction "
The closing level of this world, and the counterpart of the closing level of Stabilizer
Code World. The repetition code on $n + 1$ qubits has the checks
`site n i Z * site n (i + 1) Z`. A basis state is fixed by all of them exactly when all
neighbouring bits agree, so the code states are the superpositions of $|00\\cdots0\\rangle$ and
$|11\\cdots1\\rangle$: one qubit stored in $n + 1$. (This paragraph is said in words; the game does not
prove it.)

You are asked to supply the logical $X$: an operator $L$ that squares to one, commutes
with every check, and exchanges $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$. The first condition is new: the closing
level of Stabilizer Code World did not ask for it. The statement begins with `∃ L`,
\"there exists an `L`\"; the tactic `use` supplies it, as it supplied `X ⊗ X ⊗ X` there.
"

namespace QI

/-- The repetition code of any length has a logical $X$. -/
Statement logical_X_n (n : Nat) : ∃ L : Mat (cdim 2 n), L * L = 1
    ∧ (∀ i, i + 1 ≤ n → L * (site n i Z * site n (i + 1) Z) = site n i Z * site n (i + 1) Z * L)
    ∧ L *ᵥ kpow ket0 n = kpow ket1 n ∧ L *ᵥ kpow ket1 n = kpow ket0 n := by
  Hint (hidden := true) "Supply the operator that flips every qubit."
  use tpow X n
  constructor
  Hint (hidden := true) "The goal is that `tpow X n` squares to one. That is `tpow_sq` of Induction World. Apply it."
  apply tpow_sq
  exact X_sq
  constructor
  intro i h
  Hint (hidden := true) "Level 8 proved this under the condition that both qubits are in the register. Apply `X_all_comm_check`; the condition is asked for next."
  apply X_all_comm_check
  exact h
  constructor
  rw [tpow_mulVec, X_ket0]
  rw [tpow_mulVec, X_ket1]

end QI

Conclusion "
You have carried the core of Stabilizer Code World to a chain of any length: on a chain of
two or more qubits a bit flip changes the sign of a neighbouring check (level 6), and for
every length the stored qubit has a logical $X$ that commutes with the checks. The code protects against bit
flips only. The condition $L^2 = 1$, which the three-qubit level did not ask for, matters: without it, the projector onto the code
states followed by `tpow X n` would also satisfy the other three conditions. That
operator sends every state orthogonal to the code states to zero, so on a chain of two
or more qubits it is no reversible operation on the register.
"

NewTheorem QI.X_all_comm_check

open QI
