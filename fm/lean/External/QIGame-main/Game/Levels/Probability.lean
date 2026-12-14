import Game.Levels.Probability.L01_NotEqual
import Game.Levels.Probability.L02_NotZero
import Game.Levels.Probability.L03_Different
import Game.Levels.Probability.L04_ErrorChanges
import Game.Levels.Probability.L05_Real
import Game.Levels.Probability.L06_NotNegative
import Game.Levels.Probability.L07_ProbNonneg
import Game.Levels.Probability.L08_AtMostOne
import Game.Levels.Probability.L09_Impossible
import Game.Levels.Probability.L10_NotCommute

World "Probability"
Title "Probability World"

Introduction "
Every statement so far was an equation. This world proves statements of two other kinds:
that two things are different, $A \\neq B$, and inequalities between numbers, such as $0 \\le p$
and $p \\le 1$.

With them you can say what Measurement World could not: a normalised vector is not the zero
vector, a detected error really changes the state, and the weight that the Born rule gives
to an outcome in a normalised state is a real number between zero and one.

No new tactic is needed. A statement `A ≠ B` is proved by contradiction with `intro`,
`apply` and `exact`, and the rules for `≤` have premises, which `apply` turns into goals.
"
