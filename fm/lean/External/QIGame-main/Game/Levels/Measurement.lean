import Game.Levels.Measurement.L01_Orthogonal
import Game.Levels.Measurement.L02_Unitary
import Game.Levels.Measurement.L03_Superposition
import Game.Levels.Measurement.L04_Plus
import Game.Levels.Measurement.L05_TwoOutcomes
import Game.Levels.Measurement.L06_Born
import Game.Levels.Measurement.L07_Eigen
import Game.Levels.Measurement.L08_Error
import Game.Levels.Measurement.L09_BellNorm
import Game.Levels.Measurement.L10_Correlation

World "Measurement"
Title "Measurement World"

Introduction "
So far the game has had states but no way to compare two of them. This world adds the
inner product `⟪u, v⟫`, the number that physicists write $\\langle u | v\\rangle$. With it you can say that
two states are orthogonal, that a state is normalised, and what weight the Born rule gives
to an outcome of a measurement.

The world ends with two results. An error that a check detects makes the state orthogonal
to the original. And in the Bell state, a measurement of $X$ on both qubits gives equal
outcomes.

In this world the numbers have no order yet, so nothing here says that a probability lies
between zero and one; Probability World adds that. What is proved here are equations
between weights. When the texts call a weight a
probability, they use what holds for complex vectors: the weight of a projector in a
normalised state is a real number between zero and one.
"
