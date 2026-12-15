import Game.Levels.MPS.L02_Gauge

World "MPS"
Level 3
Title "Gauge freedom"

Introduction "
On a ring the two remaining factors $T$ and $T'$ meet under the trace and cancel as well.
The tensors $A$ and $B$ of the last level therefore describe the same state.

Level 2 is in your list as `gauge_wprod`. It has three assumptions. First state what you
want from it with `have`. Then use it as you used `kron_sq` in Two-Qubit World: apply it,
and hand over the three assumptions it asks for.
"

namespace QI

/-- Two tensors related by a change of gauge have the same amplitudes. -/
Statement gauge_amp {d D : Nat} (A B : Fin d → Mat D) (T T' : Mat D) (h1 : T * T' = 1) (h2 : T' * T = 1)
    (hB : ∀ s, B s = T * A s * T') (w : List (Fin d)) : amp B w = amp A w := by
  Hint (strict := true) (hidden := true) "State as a fact `h` what level 2 says about the ordered product of `B` along `w`."
  Hint (strict := true) (hidden := true) "Type `have h : wprod B w = T * wprod A w * T'`."
  have h : wprod B w = T * wprod A w * T'
  Hint "This is the statement of level 2, `gauge_wprod`. Apply it: Lean reads the tensors and the gauge matrices off the goal and asks for the three assumptions of that level, in their order."
  Hint (hidden := true) "Type `apply gauge_wprod`."
  apply gauge_wprod
  exact h1
  exact h2
  exact hB
  Hint (strict := true) "You now have `h`. Write the amplitudes as traces and use `h`."
  rw [amp_def, amp_def, h]
  rw [trace_mul_comm, ← mul_assoc, h2, one_mul]

end QI

Conclusion "This freedom is what canonical forms use: one looks for a $T$ that makes the matrices satisfy a convenient condition. Level 6 starts from a tensor that satisfies such a condition; when one can be reached is a separate question."

NewTheorem QI.gauge_wprod

open QI
