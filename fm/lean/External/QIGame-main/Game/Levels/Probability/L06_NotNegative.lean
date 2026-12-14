import Game.Levels.Probability.L05_Real

World "Probability"
Level 6
Title "Not negative"

Introduction "
The numbers of the game are complex. For them $a \\le b$ means that $b - a$ is real and not
negative. So $0 \\le z$ says that $z$ is real and not negative, and $z \\le 1$ says that $z$ is
real and at most one. Two numbers with different imaginary parts, such as $0$ and $i$, are
not compared at all.

Two rules, each with two premises:

`add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b`,

`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`.

On a goal `0 ≤ x + y`, `apply add_nonneg` leaves two goals, `0 ≤ x` and `0 ≤ y`: one for
each premise. Lean stays with the first goal until it is closed, and then shows the next.

Type `≤` as `\\le`.
"

namespace QI

/-- A sum of two products of numbers that are not negative is not negative. -/
Statement mixture_nonneg (a b p q : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ a * p + b * q := by
  Hint "The goal is a sum. It is not negative if both terms are not negative: `apply add_nonneg`."
  apply add_nonneg
  Hint "This goal is a product. A product is not negative if both factors are not negative: `apply mul_nonneg`. That leaves one goal for each factor."
  apply mul_nonneg
  exact ha
  exact hp
  apply mul_nonneg
  exact hb
  exact hq

end QI

Conclusion "Choose one of two preparations with probabilities $a$ and $b$, where $a + b = 1$. If they give an outcome with probabilities $p$ and $q$, the outcome occurs with probability $ap + bq$. This level shows that such a number is not negative."

NewTheorem QI.add_nonneg QI.mul_nonneg QI.expect_real

open QI
