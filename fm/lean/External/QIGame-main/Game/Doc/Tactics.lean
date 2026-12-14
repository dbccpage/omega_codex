import GameApi

/--
`rfl` closes a goal of the form `A = A`, where both sides are literally the same expression.
-/
TacticDoc rfl insert "rfl"

/--
`rw [h]` rewrites the goal with the equation `h : a = b`: it finds the first place where
`a` fits and replaces every occurrence of that expression by `b`.

* `rw [← h]` uses the equation from right to left, turning `b` into `a`.
  Type the arrow as `\l`.
* `rw [h1, h2, h3]` performs several rewrites in order.
* `rw [mul_assoc X Z]` tells Lean which factors you mean when a rule fits in several places.
* `rw [h1] at h2` rewrites the assumption `h2` instead of the goal (Logic World shows this).
* From Pauli World level 4: `nth_rewrite 2 [h]` changes only the second copy, when
  `rw [h]` would change them all.
* From Pauli World level 4: `repeat rw [mul_assoc]` rewrites again and again until the rule no longer applies, here
  until every bracket of a product stands on the right. Do not use it with a rule that
  always applies again, such as `add_comm`: Lean then gives up only after a long wait.

When all its rewrites are done, `rw` closes the goal by itself if both sides have become identical.
-/
TacticDoc rw insert "rw [$,]"

/--
`nth_rewrite 2 [h]` rewrites like `rw [h]`, but only at the second place where `h` fits.
Places are counted through the whole goal from left to right, a larger expression before
the parts inside it; with several numbers, the first place chosen fixes what the letters
in `h` stand for, and later places must match that. In
`A * 1 = A`, `nth_rewrite 2 [← mul_one A]` changes only the `A` on the right. Several
places may be listed, `nth_rewrite 1 3 [h]`, and `at h2` works as for `rw`.
-/
TacticDoc nth_rewrite insert "nth_rewrite $_ [$,]"

/-- `symm` exchanges the two sides of the goal: `A = B` becomes `B = A`. -/
TacticDoc symm insert "symm"

-- `rw [rule] at h` rewrites the assumption `h` instead of the goal (taught in Logic World).

/--
`have h : A = B` sets the intermediate fact `A = B` as a new goal. Once you have proved
it, the original goal returns with `h` among your assumptions, ready for `rw [h]`.
-/
TacticDoc «have» insert "have $_ : $+"

/--
`induction w with s w ih` proves a statement about every list `w`: first for the empty
list `[]`, then for `s :: w`, where the statement for `w` is available as the assumption
`ih`. For a number, `induction n with n ih` gives the cases `0` and `n + 1`.
-/
TacticDoc induction insert "induction $_ with $+ $+ $+"

/--
`exact h` closes the goal when `h` says exactly what the goal says. `h` can be an
assumption or a theorem you own: `exact H_X_H`. A theorem that holds for every operator or
vector needs to be told which one, as in `exact prob_eq A`; or use `apply`, which finds
them from the goal.
-/
TacticDoc exact insert "exact $_"

/--
`intro h` proves a goal of the form `P → Q` by assuming `P` under the name `h`. For a goal
`∀ A, …` it fixes an arbitrary `A`: `intro A`. Several at once: `intro S E`.
-/
TacticDoc intro insert "intro $+"

/--
`apply thm` uses a theorem of the form "if … then `Q`" backwards: when the goal is `Q`, it
is replaced by what the theorem needs. If the theorem needs nothing, `apply thm` closes the
goal, and Lean fills in the operators and vectors the theorem speaks of.
-/
TacticDoc apply insert "apply $_"

/-- `constructor` splits a goal `P ∧ Q` into the two goals `P` and `Q`. -/
TacticDoc constructor insert "constructor"

/--
`cases h with h1 h2` takes an assumption `h : P ∧ Q` apart into `h1 : P` and `h2 : Q`.
For `h : ∃ B, …` use `cases h with B hB`: it names the object `B` and puts what is known
about it in `hB`.
-/
TacticDoc cases insert "cases $_ with $+ $+"

/--
`use B` proposes `B` when the goal asks for an object: a goal `∃ B, …`, or a goal that is a
bundle of an object and its properties, such as `Inverse A`. Lean then asks for the proofs
that it does not find among your assumptions.
-/
TacticDoc use insert "use $_"

/--
`omega` proves a goal that is a statement about natural numbers built from `+`, `=`, `≠`,
`≤` and `<`, using the assumptions of that kind that it finds. For example it proves
`i ≤ n` when `h : i + 1 ≤ n` is among the assumptions, and it proves `i + 1 ≠ i`.
-/
TacticDoc omega insert "omega"

/--
`tidy` does routine clean-up in the goal. It removes factors `1` (such as `A * 1`, `1 * A`,
`1 *ᵥ ψ`, `1 • A`), zeros (such as `A + 0`, `0 + A`, `0 * A`, `A * 0`, `0 • A`, and tensor
products with `0`), and double minus signs (`- -A`), wherever they stand in the goal, and
nothing else. Like `rw`, it closes the goal when the two sides have become identical.

It does not move a single minus sign, and it does not know that `1 ⊗ 1 = 1`: those steps
stay yours. Every rule it uses can also be used by hand with `rw`, once the rule is in
your list. If there is nothing of this kind to remove in the goal, `tidy` says so.
-/
TacticDoc tidy insert "tidy"
