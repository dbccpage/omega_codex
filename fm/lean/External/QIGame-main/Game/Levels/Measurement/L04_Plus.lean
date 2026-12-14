import Game.Levels.Measurement.L03_Superposition

World "Measurement"
Level 4
Title "The state |+⟩"

Introduction "
`ketp` is the state $|{+}\\rangle = (|0\\rangle + |1\\rangle)/\\sqrt{2}$:

`ketp_def : ketp = c • (ket0 + ket1)`.

It is the superposition of level 3 with $|0\\rangle$ for $u$ and $|1\\rangle$ for $v$. Level 3 is in
your list as `super_norm`; use it as you used `kron_sq` in Two-Qubit World: apply it, and
hand over the facts it asks for. They are the four overlaps of level 1.
"

namespace QI

/-- The state $|{+}\rangle$ is normalised. -/
Statement ketp_norm : ⟪ketp, ketp⟫ = 1 := by
  Hint "Unfold `ketp`."
  Hint (hidden := true) "Type `rw [ketp_def]`."
  rw [ketp_def]
  Hint "The goal is the conclusion of level 3, with `ket0` for `u` and `ket1` for `v`. Apply `super_norm`."
  Hint (hidden := true) "Type `apply super_norm`."
  apply super_norm
  Hint "It asks for four overlaps, in the order of its assumptions. The first is `⟪ket0, ket0⟫ = 1`, a fact from level 1."
  Hint (hidden := true) "Type `exact inner_ket0_ket0`."
  exact inner_ket0_ket0
  Hint "Then `⟪ket1, ket1⟫ = 1`."
  Hint (hidden := true) "Type `exact inner_ket1_ket1`."
  exact inner_ket1_ket1
  Hint "Then the overlap of `ket0` with `ket1`, which is zero."
  exact inner_ket0_ket1
  Hint "The last one has the two states in the other order."
  Hint (hidden := true) "Type `exact inner_ket1_ket0`."
  exact inner_ket1_ket0

end QI

Conclusion "No computation was needed: the computation is level 3."

NewDefinition QI.ketp
NewTheorem QI.ketp_def QI.super_norm

open QI
