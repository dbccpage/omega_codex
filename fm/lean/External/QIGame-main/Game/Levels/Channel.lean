import Game.Levels.Channel.L01_Unitary
import Game.Levels.Channel.L02_Kraus
import Game.Levels.Channel.L03_Dephasing
import Game.Levels.Channel.L04_DephaseTrace
import Game.Levels.Channel.L05_Coherence
import Game.Levels.Channel.L06_PartialTrace
import Game.Levels.Channel.L07_Hermitian
import Game.Levels.Channel.L08_FirstHalf
import Game.Levels.Channel.L09_Joint
import Game.Levels.Channel.L10_Dilation

World "Channel"
Title "Quantum Channel World"

Introduction "
A closed system evolves unitarily: its state $\\rho$ becomes $U\\rho U^\\dagger$. Now prepare a second
system, the environment, in a fixed state, let the two evolve together unitarily, and
ignore the environment afterwards. What happens to the first system is a *quantum
channel*, and in general it is not unitary. In this world you go from the first kind of
evolution to the second. You show that a channel keeps the trace of a density operator,
study the channel that destroys coherence, dephasing, and at the end obtain it from a
unitary interaction with a second qubit.

A density operator $\\rho$ is a positive operator of trace one; positive means Hermitian with
no negative eigenvalue. The game has no rule that speaks of positivity, so the levels use
the trace only. What is said about positivity is said in words.
"
