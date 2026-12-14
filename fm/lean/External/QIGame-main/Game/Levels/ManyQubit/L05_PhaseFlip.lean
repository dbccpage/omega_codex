import Game.Levels.ManyQubit.L04_CheckAnti

World "ManyQubit"
Level 5
Title "A phase flip on |00…0⟩ and on |11…1⟩"

Introduction "
Now states. In Stabilizer Code World you proved that the first check leaves $|000\\rangle$ and
$|111\\rangle$ unchanged (level 2 there), and that a superposition of states fixed by a check is
fixed too (level 3). On a chain the two states are $|00\\cdots0\\rangle$ and $|11\\cdots1\\rangle$. This level finds
what one factor of a check does to each of them, and level 7 combines the two to show that
every check fixes their equal superposition, the GHZ state.

`kpow ket0 n` is $|00\\cdots0\\rangle$. A phase flip on any one qubit leaves it unchanged,
because $Z$ leaves $|0\\rangle$ unchanged. The general rule is

`site_fix : A *ᵥ v = v → site n i A *ᵥ kpow v n = kpow v n`.

This rule has a premise. When the goal is its conclusion, applying the rule replaces the
goal by the premise, as in level 6 of Stabilizer Code World.

`kpow ket1 n` is $|11\\cdots1\\rangle$, and $Z$ changes the sign of $|1\\rangle$. The rule is

`site_flip : i ≤ n → A *ᵥ v = -v → site n i A *ᵥ kpow v n = -kpow v n`.

It has two premises: that $i$ is a qubit of the register, and how $A$ acts on $v$. After
you apply the rule you are asked for them in this order.
"

namespace QI

/-- A phase flip on one qubit of the register leaves $|00\cdots0\rangle$ unchanged and changes the sign of $|11\cdots1\rangle$. -/
Statement Z_site_both {n i : Nat} (h : i ≤ n) :
    site n i Z *ᵥ kpow ket0 n = kpow ket0 n ∧ site n i Z *ᵥ kpow ket1 n = -kpow ket1 n := by
  constructor
  Hint "First `|00…0⟩`. The goal has the form of the conclusion of `site_fix`. Apply that rule."
  Hint (hidden := true) "Type `apply site_fix`."
  apply site_fix
  Hint "What remains is how `Z` acts on `ket0`, a fact from Two-Qubit World."
  exact Z_ket0
  Hint "Now `|11…1⟩`. The goal has the form of the conclusion of `site_flip`. Apply that rule."
  Hint (hidden := true) "Type `apply site_flip`."
  apply site_flip
  exact h
  exact Z_ket1

/-- A phase flip on one qubit leaves `|00…0⟩` unchanged. -/
theorem Z_site_zeros {n i : Nat} : site n i Z *ᵥ kpow ket0 n = kpow ket0 n := site_fix Z_ket0
/-- A phase flip on one qubit of the register changes the sign of `|11…1⟩`. -/
theorem Z_site_ones {n i : Nat} (h : i ≤ n) : site n i Z *ᵥ kpow ket1 n = -kpow ket1 n := (Z_site_both h).2

end QI

Conclusion "The first half did not use the condition: beyond the register the operator is the identity, which fixes the state too. The second half needs it. Beyond the register it would say that $|11\\cdots1\\rangle$ equals minus itself, which is false for a state that is not zero. From the next level on each half is a rule in your list: the first without the condition `i ≤ n`, the second with it."

NewTheorem QI.site_fix QI.site_flip QI.check_anti

open QI
